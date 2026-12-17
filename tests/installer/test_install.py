#!/usr/bin/env python3
# SPDX-License-Identifier: BSD-2-Clause-Patent
"""Offline acceptance: real geometry, complete unified boot-manager transactions across all four layouts, no physical device IO."""
import argparse
import base64
import contextlib
from dataclasses import replace
from functools import wraps
import hashlib
import io
import json
import os
from pathlib import Path
import re
import runpy
import shlex
import shutil
import struct
import subprocess
import sys
import tarfile
import tempfile
import unittest
from unittest.mock import patch
import zlib

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO / 'tools/installer'))
sys.path.insert(0, str(REPO / 'boot/menu'))
import config as menu_config  # noqa: E402
import identity  # noqa: E402
import main  # noqa: E402
import sensors  # noqa: E402
from layout import (  # noqa: E402
    ALIGN,
    CFG,
    GIB,
    LAYOUT_SYSTEMS,
    LAYOUTS,
    SECTOR,
    TYPES,
    MACOS_NAME,
    Partition,
    Table,
    commands,
    disk_capacity_mib,
    keep_partitions,
    macos_bytes,
    parse,
    plan,
    validate,
)
from sparse import MAGIC, logical_size, zero_image  # noqa: E402

SERIAL = 'FIXTURE'
GUID = '00000000-0000-0000-0000-000000000001'
RECORDED = None
LOG_DIR = None
HOOK = runpy.run_path(str(REPO / 'tools/boot-hook.py'))
AVBTOOL = REPO / 'tools/build-support/avbtool.py'
BOOT_BYTES = 4 * 1024 * 1024
AUX_BYTES = 5 * 4096


def captured(table):
    lines = [f'Disk /dev/sda: {table.sectors} sectors, 473.8 GiB',
             'Sector size (logical/physical): 4096/4096 bytes',
             'Disk identifier (GUID): ' + table.guid,
             f'First usable sector is 6, last usable sector is {table.last}']
    for p in table.parts:
        lines.append(f'{p.number:3} {p.first} {p.last} 1.0 GiB  FFFF {p.name}')
    for p in table.parts:
        lines += [f'Partition GUID code: {p.kind}', f'Partition unique GUID: {p.guid}',
                  f'First sector: {p.first}', f'Last sector: {p.last}', f'Attribute flags: {p.flags}',
                  f"Partition name: '{p.name}'"]
    return '\n'.join(lines)


def original_table():
    if RECORDED:
        return parse(RECORDED.read_text())
    # Public fixture retains only model-wide geometry; identities are synthetic. An Android, Linux and macOS install.
    parts = [Partition(p['number'], p['first'], p['last'], p['name'], p['type'], GUID)
             for p in CFG['protected']]
    for n, first, last, name in [(15, 3617586, 56046385, 'userdata'),
                                (16, 56047616, 71776255, 'linux_rootfs'),
                                (17, 71776256, 97990655, 'linux_data'),
                                (18, 97990656, 98252799, 'macos_esp'),
                                (19, 98252800, 98254847, 'macos_nvram'),
                                (20, 98254848, 124196858, MACOS_NAME)]:
        parts.append(Partition(n, first, last, name, TYPES[name], GUID))
    return Table(CFG['disk_sectors'], CFG['last_usable_lba'], GUID, parts)


def installed_table(layout='android-linux-macos', **sizes):
    """A tablet as this version installs it, with synthetic partition GUIDs."""
    table = plan(original_table(), layout, 0, **sizes)
    return replace(table, parts=[replace(p, guid=p.guid or GUID) for p in table.parts])


def earlier_layout_table():
    """The layout before the system disk: a system volume (macos_root) and Data (macos_data) where macos is now."""
    table = installed_table()
    macos = table.part(MACOS_NAME)
    split = macos.first + 48 * GIB // SECTOR
    return replace(table, parts=table.parts[:-1] + [
        Partition(macos.number, macos.first, split - 1, 'macos_root', TYPES[MACOS_NAME], GUID),
        Partition(macos.number + 1, split, macos.last, 'macos_data', TYPES[MACOS_NAME], GUID)])


def distinct(table):
    """TABLE with a unique GUID and attributes of its own for every partition, so that keeping them is observable."""
    return replace(table, parts=[replace(p, guid=f'{p.number:08X}-0000-4000-8000-000000000000', flags=f'{p.number:016X}')
                                 for p in table.parts])


def stock_table():
    table = original_table()
    return replace(table, parts=table.parts[:14] + [replace(table.part('userdata'), last=table.last)])


def sealed_boot(data, total_bytes=AUX_BYTES):
    return (data + bytes(total_bytes))[:total_bytes - 64] + b'AVBf' + bytes(60)


def sparse_fill_zero(logical_bytes):
    blocks = logical_bytes // 4096
    return struct.pack('<IHHHHIIIIHHIII', MAGIC, 1, 0, 28, 12, 4096, blocks, 1, 0, 0xCAC2, 0, blocks, 16, 0)


def make_arm64_image(tag=b'kernel', size=4096, image_size=None, efi_stub=True):
    buf = bytearray(size)
    code0 = 0xFA405A4D if efi_stub else 0xD503201F
    struct.pack_into('<IIQQQ', buf, 0, code0, 0x14000000 | ((64 - 4) // 4), 0, image_size or (2 * size), 0x0A)
    if efi_stub:
        buf[:2] = b'MZ'
    buf[56:60] = b'ARMd'
    buf[64:64 + len(tag)] = tag
    return bytes(buf)


def make_v4_android_raw(kernel, ramdisk=b'gki-ramdisk', cmdline=b'console=ttynull bootconfig'):
    hdr = bytearray(4096)
    struct.pack_into('<8sIIII', hdr, 0, b'ANDROID!', len(kernel), len(ramdisk), 0x1E0001A7, 1584)
    struct.pack_into('<I', hdr, 40, 4)
    hdr[44:44 + len(cmdline)] = cmdline
    out = bytes(hdr) + kernel + bytes(-len(kernel) % 4096)
    if ramdisk:
        out += ramdisk + bytes(-len(ramdisk) % 4096)
    return out


# This tablet's persist registry and SoC identity as the RAM installer reports them (mainline socinfo), and the
# same identity as Android's /sys/devices/soc0 shows it.
REGISTRY = {'registry/registry/sns_reg_accel': b'{"accel": 1}\n', 'registry/registry/sns_reg_als': b'\x00\x01als',
            'registry/sns_reg_version': b'4\n', 'registry/parsed_file_list.csv': b'a.json,1\n'}
SOCINFO = ('SOC0 soc_id 639\nSOC0 revision 2.0\nSOCINFO hardware_platform 8\n'
           'SOCINFO hardware_platform_subtype 0\nSOCINFO platform_version 65536')
INSTALLED_IDENTITY = identity.pack(
    bytes.fromhex('1122334455667788'), bytes.fromhex('020000000001'), 'C02ABCDEF1', 'C021234567890ABCD',
)


# The 32-byte version 1 record: magic, version 1, ECID, Wi-Fi MAC, six zero bytes, CRC-32.
VERSION_1_BODY = (b'DRID' + struct.pack('<HH', 1, 0) + bytes.fromhex('1122334455667788') + bytes.fromhex('020000000001')
                  + bytes(6))
VERSION_1_IDENTITY = VERSION_1_BODY + struct.pack('<I', zlib.crc32(VERSION_1_BODY))
ANDROID_SOC0 = dict(hw_platform=b'MTP\n', platform_subtype=b'Unknown\n', platform_subtype_id=b'0\n',
                    platform_version=b'65536\n', revision=b'2.0\n', soc_id=b'639\n')


def fdt(banks, granted):
    """A flattened device tree holding what tools/erhai-memory.py reads: two-cell address and size, the DDR regions
    and the memory ABL grants."""
    strings, body, offsets = bytearray(), bytearray(), {}
    cells = struct.pack('>I', 2)
    pairs = lambda rows: b''.join(struct.pack('>QQ', a, b - a) for a, b in rows)

    def node(name, props, *children):
        body.extend(struct.pack('>I', 1) + name.encode() + bytes(1 + -(len(name) + 1) % 4))
        for key, value in props.items():
            if key not in offsets:
                offsets[key] = len(strings)
                strings.extend(key.encode() + b'\0')
            body.extend(struct.pack('>3I', 3, len(value), offsets[key]) + value + bytes(-len(value) % 4))
        for child in children:
            child()
        body.extend(struct.pack('>I', 2))

    node('', {'#address-cells': cells, '#size-cells': cells},
         lambda: node('ddr-regions', {f'region{i}': pairs([row]) for i, row in enumerate(banks)}),
         lambda: node('memory@80000000', {'device_type': b'memory\0', 'reg': pairs(granted)}),
         lambda: node('reserved-memory', {'#address-cells': cells, '#size-cells': cells, 'ranges': b''}))
    body.extend(struct.pack('>I', 9))
    start = 40 + 16
    return (struct.pack('>10I', 0xD00DFEED, start + len(body) + len(strings), start, start + len(body), 40, 17, 16, 0,
                        len(strings), len(body)) + bytes(16) + bytes(body) + bytes(strings))


FDT_12 = fdt([(0x80000000, 0x380000000)], [(0x80000000, 0xC0000000), (0x100000000, 0x380000000)])
FDT_16 = fdt([(0x80000000, 0x480000000)], [(0x80000000, 0xC0000000), (0x100000000, 0x480000000)])


def memory_record(blob, directory):
    path = Path(directory) / 'live.dtb'
    path.write_bytes(blob)
    return runpy.run_path(str(main.MEMORY_RULES))['extract'](path)


def registry_tar():
    stream = io.BytesIO()
    with tarfile.open(fileobj=stream, mode='w') as archive:
        for name, data in sorted(REGISTRY.items()):
            info = tarfile.TarInfo('sensors/' + name)
            info.size = len(data)
            archive.addfile(info, io.BytesIO(data))
    return stream.getvalue()


def abl_target(boot):
    # Model the board's missing-AVB-footer rejection, not signature verification. The parked
    # RAM installer is read-only and its session ends in fastboot.
    if boot[-64:-60] != b'AVBf':
        return 'fastboot'
    return 'installer' if boot.startswith(b'installer') else 'system'


def sha(data):
    return hashlib.sha256(data).hexdigest()


class FakeSerial:
    def __init__(self, table, android_boot, version=None, fail_backup=False):
        self.table = table
        self.before = table
        self.commands = []
        self.files = {}
        self.version = version
        self.fail_backup = fail_backup
        self.live = {
            'boot_a': android_boot,
            'init_boot_a': sealed_boot(b'init_boot_a', AUX_BYTES),
            'vendor_boot_a': sealed_boot(b'vendor_boot_a', AUX_BYTES),
        }
        for n in main.TRIPLET:
            self.files['/dev/disk/by-partlabel/' + n] = self.live[n]
            self.files['/run/linux/var/lib/erhai/switch/android/' + n.removesuffix('_a') + '.img'] = self.live[n]
        self.files['/run/esp/EFI/DARWIN/BOOT.BIN'] = b'old payload'
        self.files['/run/esp/EFI/DARWIN/VERSION'] = json.dumps(version).encode()
        self.files['/run/esp/EFI/UniXNU/UniXNU.efi'] = b'old unixnu efi'
        self.files['/run/esp/EFI/UniXNU/unixnu.toml'] = b'# customized unixnu.toml\n'
        self.files['/run/esp/' + sensors.PACK] = b'installed pack'
        self.files['/run/esp/' + identity.FILE] = INSTALLED_IDENTITY
        self.files['/sys/firmware/fdt'] = FDT_12
        self.sensors_fail = False
        self.sdam = bytearray(8)
        self.pstore_console = ''
        self.trial_boot_mode = 'healthy'
        self.project_id = '24926'

    def close(self):
        pass

    def inspect(self):
        return (f'MODEL=OnePlus Pad 2 Pro\nCMDLINE=oplusboot.prjname={self.project_id} oplusboot.serialno=FIXTURE '
                'rdinit=/init erhai.installer=1\nSECTOR=4096\nTABLE\n' + captured(self.table) +
                '\nMOUNTS\nproc /proc proc rw 0 0\ntmpfs /run tmpfs rw 0 0\n')

    def run(self, command, **kwargs):
        self.commands.append(command)
        print('SERIAL ' + command)
        if command == 'installer-device inspect':
            return self.inspect()
        if command == 'installer-device boot-info':
            return '\n'.join(f'{n} {len(v)}\n{sha(v)}  /dev/disk/by-partlabel/{n}' for n, v in self.live.items())
        if command == 'installer-device version':
            return json.dumps(self.version)
        if command == 'installer-device sensors':
            if self.sensors_fail:
                raise RuntimeError('SOC0 soc_id 639\nSensor read did not finish within 60 seconds\n')
            self.files['/run/sensors/persist.tar'] = registry_tar()
            return SOCINFO
        if command == 'installer-device clear-boot-state':
            self.sdam = bytearray(b'\x00\x00\x00\x00\x00\x00\x01\xfe')
            self.pstore_console = ''
            return ''
        if command == 'installer-device clear-sdam-guard':
            self.sdam = bytearray(8)
            return ''
        if command.startswith('installer-device set-next-boot '):
            target = command.split()[2]
            target_id = {'android': 1, 'macos': 2, 'linux': 3}[target]
            self.sdam[0] = target_id
            self.sdam[1] = (~target_id) & 0xFF
            return ''
        if command == 'installer-device check-default-boot':
            b64 = base64.b64encode(self.sdam).decode('ascii') if self.sdam is not None else 'bad!'
            return f'SDAM_B64={b64}\nCONSOLE\n{self.pstore_console}'
        test = re.fullmatch(r'if \[ -f (\S+) \]; then echo present; fi', command)
        if test:
            return 'present' if test[1] in self.files else ''
        for src, dst in re.findall(r'cp (\S+) (\S+)\.NEW && sync && mv \2\.NEW \2', command):
            self.files[dst] = self.files[src]
        if command.startswith('sgdisk --backup='):
            self.files['/run/gpt.bin'] = b'fixture-gpt-backup'
        elif command.startswith('sgdisk --load-backup='):
            self.table = self.before
        elif command.startswith('sgdisk --set-alignment='):
            parts = {p.number: p for p in self.table.parts}
            new = {}
            for arg in shlex.split(command)[2:-1]:
                option, value = arg.split('=', 1)
                fields = value.split(':')
                n = int(fields[0])
                if option == '--delete':
                    del parts[n]
                elif option == '--new':
                    new[n] = dict(number=n, first=int(fields[1]), last=int(fields[2]),
                                  guid=GUID, flags='0000000000000000')
                elif option in ('--typecode', '--change-name', '--partition-guid'):
                    key = {'--typecode': 'kind', '--change-name': 'name', '--partition-guid': 'guid'}[option]
                    new[n][key] = fields[1]
                elif option == '--attributes':
                    new[n]['flags'] = fields[-1].removeprefix('0x')
            parts.update({n: Partition(**p) for n, p in new.items()})
            self.table = replace(self.table, parts=[parts[n] for n in sorted(parts)])
        elif command.startswith('sgdisk --verify'):
            return 'No problems found. 1230 free sectors available.'
        elif command.startswith('sha256sum '):
            path = shlex.split(command)[1]
            name = path.removeprefix('/dev/disk/by-partlabel/')
            return sha(self.live[name] if name in self.live else self.files[path]) + '  ' + path
        return ''

    def download(self, remote, local):
        self.commands.append('DOWNLOAD ' + remote)
        print('SERIAL base64 ' + remote + ' -> ' + str(local))
        name = remote.removeprefix('/dev/disk/by-partlabel/')
        data = self.live[name] if name in self.live else self.files[remote]
        Path(local).write_bytes(data[:-1] if self.fail_backup and 'boot_a' in remote else data)

    def upload(self, local, remote):
        self.commands.append('UPLOAD ' + remote)
        print('SERIAL upload ' + str(local) + ' -> ' + remote)
        self.files[remote] = Path(local).read_bytes()

    def reboot_bootloader(self):
        self.commands.append('reboot-bootloader')
        print('SERIAL reboot-bootloader')


class FakeFastboot:
    def __init__(self, serial):
        self.channel = serial
        self.base = ['fake-fastboot', '-s', SERIAL]
        self.commands = []
        self.trial_boots = 0

    def run(self, *args):
        self.commands.append(tuple(map(str, args)))
        print('HOST ' + shlex.join([*self.base, *map(str, args)]))
        if args[:1] == ('getvar',):
            name = args[1]
            value = {'current-slot': 'a', 'unlocked': 'yes', 'is-userspace': 'no'}.get(name)
            if name == 'partition-size:boot_a':
                value = hex(len(self.channel.live['boot_a']))
            elif name.startswith('partition-size:'):
                value = hex(self.channel.table.part(name.split(':', 1)[1]).size)
            return f'(bootloader) {name}: {value}\nOKAY'
        if args[:1] == ('boot',):
            if abl_target(self.channel.live['boot_a']) == 'fastboot':
                # This bootloader refuses `fastboot boot` while boot_a lacks an AVB footer.
                raise subprocess.CalledProcessError(1, args, "FAILED (remote: 'Failed to load/authenticate boot image: Load Error')")
            booted = Path(args[1]).read_bytes()
            if main.STAGE0_META_MAGIC in booted:
                self.trial_boots += 1
                toml_bytes = self.channel.files.get('/run/esp/EFI/UniXNU/unixnu.toml', b'')
                if f'erhai-reset-after={main.TRIAL_RESET_SECONDS}'.encode() not in toml_bytes:
                    raise AssertionError(
                        f'verify_boot_target must stage erhai-reset-after={main.TRIAL_RESET_SECONDS} before trial boot'
                    )
                mode = self.channel.trial_boot_mode
                xnu_logs = (
                    f'[0.100] DarwinBoot XNU entry\n'
                    f'[0.500] erhai-reset-after: reset at {main.TRIAL_RESET_SECONDS} s\n'
                )
                if mode == 'healthy':
                    self.channel.sdam = bytearray(8)
                    self.channel.pstore_console = xnu_logs + '[48.200] ErhaiBootMailbox: clear-attempts ok\n'
                elif mode == 'early_crash':
                    self.channel.sdam = bytearray(b'\x00\x00\x00\x00\x00\x00\x01\xfe')
                    self.channel.pstore_console = ''
                elif mode == 'launcher_hang':
                    self.channel.sdam = bytearray(b'\x00\x00\x01\xfe\x00\x00\x01\xfe')
                    self.channel.pstore_console = '[0.020] UniXNU halted before DarwinLoader\n'
                elif mode == 'xnu_hang':
                    self.channel.sdam = bytearray(b'\x00\x00\x00\x00\x11\xee\x01\xfe')
                    self.channel.pstore_console = xnu_logs
                elif mode == 'missing_sdam':
                    self.channel.sdam = None
                elif mode == 'short_sdam':
                    self.channel.sdam = bytearray(4)
        if args == ('erase', 'boot_a'):
            self.channel.live['boot_a'] = bytes(4096)
        if 'flash' in args and args[-2] in self.channel.live:
            self.channel.live[args[-2]] = Path(args[-1]).read_bytes()
        if 'flash' in args and args[-2] == 'macos_esp':
            # The bundle's ESP image replaces every file the ESP held.
            for path in [path for path in self.channel.files if path.startswith('/run/esp/')]:
                del self.channel.files[path]
        return 'OKAY'

    def variable(self, name):
        return self.run('getvar', name).split(': ', 1)[1].splitlines()[0]

    def flash(self, name, path):
        self.run('-S', '256M', 'flash', name, str(path))


class MailboxReport(unittest.TestCase):
    def test_device_mailbox_commands(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            nvmem_dir = root / 'nvmem'
            nvmem_dir.mkdir()
            dt_base = root / 'dt/soc@0/spmi@c400000'
            wrong_hdr = nvmem_dir / 'spmi_sdam0'
            wrong_hdr.mkdir()
            (dt_base / 'alt/pmic@0/nvram@7100').mkdir(parents=True)
            (wrong_hdr / 'of_node').symlink_to(dt_base / 'alt/pmic@0/nvram@7100')
            wrong_blob = bytearray(128)
            wrong_blob[0x44] = 0x02
            (wrong_hdr / 'nvmem').write_bytes(wrong_blob)

            good = nvmem_dir / 'spmi_sdam1'
            good.mkdir()
            (dt_base / 'pmic@0/nvram@7100').mkdir(parents=True)
            (good / 'of_node').symlink_to(dt_base / 'pmic@0/nvram@7100')
            nvmem_file = good / 'nvmem'
            blob = bytearray(128)
            blob[0x44] = 0x04
            blob[0x50:0x58] = b'\x00\x00\x01\xfe\x00\x00\x01\xfe'
            nvmem_file.write_bytes(blob)

            (root / 'board').write_text(
                'SDAM_OF_SUFFIX=pmic@0/nvram@7100\n'
                'SDAM_HEADER_OFFSET=68\n'
                'SDAM_HEADER_B64=BA==\n'
                'SDAM_OFFSET=80\n'
            )
            (root / 'pstore').mkdir()
            console = root / 'pstore/console-ramoops-0'
            console.write_text('trial boot\n')
            script = (REPO / 'boot/installer/device').read_text()
            script = (
                script.replace('/etc/installer-board', './board')
                .replace('/sys/fs/pstore', 'pstore')
                .replace('/sys/bus/nvmem/devices', 'nvmem')
            )

            def run(*args, env=None):
                return subprocess.run(['sh', '-c', script, 'installer-device', *args], cwd=root,
                                      capture_output=True, env=env)

            report = run('check-default-boot')
            self.assertEqual(report.returncode, 0, report.stderr)
            text = report.stdout.decode()
            self.assertIn('SDAM_B64=' + base64.b64encode(bytes(blob[0x50:0x58])).decode('ascii') + '\n', text)
            self.assertEqual(text.partition('\nCONSOLE\n')[2], 'trial boot\n')
            self.assertEqual(bytes(wrong_blob), (wrong_hdr / 'nvmem').read_bytes())

            good.rename(root / 'spmi_sdam1.hidden')
            failed = run('check-default-boot')
            self.assertNotEqual(failed.returncode, 0)
            self.assertIn(b'PMIC SDAM2 nvmem not found', failed.stderr)
            self.assertNotEqual(run('clear-boot-state').returncode, 0)
            self.assertTrue(console.exists())

            (root / 'spmi_sdam1.hidden').rename(good)
            self.assertEqual(run('clear-boot-state').returncode, 0)
            self.assertEqual(nvmem_file.read_bytes()[0x50:0x58], b'\x00\x00\x00\x00\x00\x00\x01\xfe')
            self.assertFalse(console.exists())
            self.assertEqual(run('clear-sdam-guard').returncode, 0)
            self.assertEqual(nvmem_file.read_bytes()[0x50:0x58], b'\x00' * 8)

            # Seed non-zero guard counters (0x52..0x57) and boot-stage bytes (0x70..0x71).
            seeded = bytearray(nvmem_file.read_bytes())
            seeded[0x50:0x58] = b'\x00\x00\x01\xfe\x12\xed\x03\xfc'
            seeded[0x70:0x72] = b'\xb1\xb4'
            nvmem_file.write_bytes(seeded)

            for target, expected_pair in (('android', b'\x01\xfe'), ('macos', b'\x02\xfd'), ('linux', b'\x03\xfc')):
                res = run('set-next-boot', target)
                self.assertEqual(res.returncode, 0, res.stderr)
                after = nvmem_file.read_bytes()
                self.assertEqual(after[0x50:0x52], expected_pair)
                self.assertEqual(after[0x52:0x58], b'\x01\xfe\x12\xed\x03\xfc')
                self.assertEqual(after[0x70:0x72], b'\xb1\xb4')
                self.assertEqual(bytes(wrong_blob), (wrong_hdr / 'nvmem').read_bytes())

            for bad_args in (('set-next-boot',), ('set-next-boot', 'menu'), ('set-next-boot', 'bogus')):
                bad = run(*bad_args)
                self.assertNotEqual(bad.returncode, 0)
                self.assertEqual(nvmem_file.read_bytes()[0x50:0x58], b'\x03\xfc\x01\xfe\x12\xed\x03\xfc')

            good.rename(root / 'spmi_sdam1.hidden')
            missing = run('set-next-boot', 'linux')
            self.assertNotEqual(missing.returncode, 0)
            self.assertIn(b'PMIC SDAM2 nvmem not found', missing.stderr)
            (root / 'spmi_sdam1.hidden').rename(good)

            fakebin = root / 'fakebin'
            fakebin.mkdir()
            real_dd = shutil.which('dd')
            dd_shim = fakebin / 'dd'
            dd_shim.write_text(
                f'#!/bin/sh\nfor a in "$@"; do case "$a" in of=*) exit 0;; esac; done\nexec {shlex.quote(real_dd)} "$@"\n'
            )
            dd_shim.chmod(0o755)
            mismatch = run('set-next-boot', 'android', env={**os.environ, 'PATH': f'{fakebin}:{os.environ["PATH"]}'})
            self.assertNotEqual(mismatch.returncode, 0)
            self.assertIn(b'SDAM2 next-boot readback mismatch', mismatch.stderr)


def both_formats(test):
    @wraps(test)
    def run(self):
        root = self.root
        for self.update_only in (False, True):
            with self.subTest(update_only=self.update_only):
                self.root = root / ('update' if self.update_only else 'full')
                self.root.mkdir()
                test(self)
    return run


class Acceptance(unittest.TestCase):
    update_only = False

    @classmethod
    def setUpClass(cls):
        cls._class_tmp = tempfile.TemporaryDirectory()
        cls_dir = Path(cls._class_tmp.name)
        base_board = (REPO / 'boards/erhai/board.toml').read_text(encoding='utf-8')
        cls.board_toml = cls_dir / 'board.toml'
        cls.board_toml.write_text(
            base_board.replace('boot_bytes = 0x6000000', f'boot_bytes = {BOOT_BYTES:#x}'),
            encoding='utf-8',
        )
        cls.gop_toml = REPO / 'boards/erhai/gop.toml'
        cls.stage0_bytes = (
            b'\x1f\x20\x03\xd5' * 4 + HOOK['STAGE0_META_MAGIC'] +
            bytes(HOOK['STAGE0_META_BYTES'] - 16 + HOOK['STAGE0_STACK_BYTES'])
        )
        splash_dtb = HOOK['ensure_splash_dtb'](FDT_12, 0xFC800000, 0x2B00000)
        shim = make_arm64_image(b'bootshim', size=4096, image_size=4096, efi_stub=False)
        cls.uefi_esp_bytes = HOOK['write_v2_boot'](shim, b'', splash_dtb, b'', 0, (0xA8000000, 0, 0, 0))
        cls.android_kernel = make_arm64_image(b'stock-android-kernel', size=8192)
        android_path = cls_dir / 'android_boot.img'
        HOOK['seal_boot_image'](
            make_v4_android_raw(cls.android_kernel),
            BOOT_BYTES,
            dict(rollback_index=3, rollback_index_location=0, flags=0, props={'erhai.stock': '1'}),
            AVBTOOL,
            android_path,
        )
        cls.android_boot_bytes = android_path.read_bytes()
        stage0_path = cls_dir / 'stage0.bin'
        stage0_path.write_bytes(cls.stage0_bytes)
        uefi_esp_path = cls_dir / 'uefi-esp.img'
        uefi_esp_path.write_bytes(cls.uefi_esp_bytes)
        hooked_macos_path = cls_dir / 'hooked_macos.img'
        HOOK['hook_boot_image'](
            android_path=None, no_android=True, stage0_path=stage0_path, uefi_path=uefi_esp_path,
            output_path=hooked_macos_path, board_path=cls.board_toml, gop_path=cls.gop_toml, avbtool_path=AVBTOOL,
        )
        cls.hooked_macos_boot = hooked_macos_path.read_bytes()
        hooked_android_path = cls_dir / 'hooked_android.img'
        HOOK['hook_boot_image'](
            android_path=android_path, no_android=False, stage0_path=stage0_path, uefi_path=uefi_esp_path,
            output_path=hooked_android_path, board_path=cls.board_toml, gop_path=cls.gop_toml, avbtool_path=AVBTOOL,
        )
        cls.hooked_android_boot = hooked_android_path.read_bytes()
        cls.installer_bytes = sealed_boot(b'installer rdinit=/init erhai.installer=1', BOOT_BYTES)
        cls.memory_sha256 = main.memory_identity(memory_record(FDT_12, cls_dir))

    @classmethod
    def tearDownClass(cls):
        cls._class_tmp.cleanup()

    def setUp(self):
        # Outside the checkout: the sensor pack generator refuses private output inside it.
        encode_patch = patch.object(main, 'encode', return_value=None)
        encode_patch.start()
        self.addCleanup(encode_patch.stop)
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.bundle, self.manifest = self.make_bundle('macos', self.root / 'bundle')
        self.log = io.StringIO()

    def make_bundle(self, layout='macos', directory=None, **sizes):
        bundle = Path(directory) if directory else (self.root / f'bundle-{layout}')
        bundle.mkdir(parents=True, exist_ok=True)
        systems = LAYOUT_SYSTEMS[layout]
        roles = ['installer', 'disk', 'disk_header', 'esp', 'payload', 'version', 'stage0', 'uefi_esp', 'uni_xnu_efi',
                 'unixnu_toml']
        if 'linux' in systems:
            roles.append('ext4_dxe')
        files = {}
        for role in roles:
            path = bundle / role
            if role == 'esp':
                with path.open('wb') as stream:
                    boot = bytearray(4096)
                    struct.pack_into('<H', boot, 11, 4096)
                    struct.pack_into('<H', boot, 50, 6)
                    boot[82:90] = b'FAT32   '
                    stream.write(boot)
                    stream.seek(6 * 4096)
                    stream.write(boot)
                    stream.truncate(GIB)
            elif role in ('disk', 'disk_header'):
                path.write_bytes(sparse_fill_zero(macos_bytes(layout, **sizes)))
            elif role == 'installer':
                path.write_bytes(self.installer_bytes)
            elif role == 'stage0':
                path.write_bytes(self.stage0_bytes)
            elif role == 'uefi_esp':
                path.write_bytes(self.uefi_esp_bytes)
            elif role == 'unixnu_toml':
                path.write_text(menu_config.generate_unixnu_toml(systems, board_config=self.board_toml), encoding='utf-8')
            else:
                path.write_bytes(f'new-{role}-{layout}'.encode('ascii'))
            files[role] = dict(name=role, bytes=path.stat().st_size, sha256=main.digest(path))
        manifest = dict(
            format=2,
            layout=layout,
            version='test-new',
            disk_bytes=disk_capacity_mib(layout, **sizes) * 1024 ** 2,
            store_bytes=macos_bytes(layout, **sizes),
            root_code_sha256='c' * 64,
            root_inputs_sha256='a' * 64,
            memory_sha256=self.memory_sha256,
            files=files,
        )
        (bundle / 'install.json').write_text(json.dumps(manifest))
        return bundle, manifest

    def update_bundle(self, full):
        bundle = Path(tempfile.mkdtemp(dir=self.root))
        manifest = json.loads((full / 'install.json').read_text())
        entries = manifest.pop('files')
        version = {k: v for k, v in manifest.items() if k not in ('format', 'layout', 'store_bytes')}
        manifest.update(format='update-1', files={})
        for role, name in main.update_files(manifest['layout']).items():
            target = bundle / name
            if role == 'version':
                target.write_text(json.dumps(version))
            else:
                shutil.copyfile(full / entries[role]['name'], target)
            manifest['files'][role] = dict(name=name, bytes=target.stat().st_size, sha256=main.digest(target))
        (bundle / 'install.json').write_text(json.dumps(manifest))
        return bundle

    def app(self, action='install', apply=False, layout='macos', table=None, fail=False, bundle=None, next_boot=None):
        if bundle is None and layout != 'macos' and action in ('install', 'resume', 'update'):
            bundle_dir = self.root / f'bundle-{layout}'
            if not bundle_dir.exists():
                self.make_bundle(layout, bundle_dir)
            bundle = bundle_dir
        use_bundle = bundle or self.bundle
        if self.update_only:
            use_bundle = self.update_bundle(use_bundle)
        manifest = json.loads((use_bundle / 'install.json').read_text())
        args = argparse.Namespace(
            serial=SERIAL, fastboot='fake-fastboot', bundle=use_bundle,
            installer_image=None, port=None, layout=layout, action=action, work=self.root / (action + '-' + layout),
            erase_android=apply and action != 'update', execute=apply and action == 'update',
            android_backup=None, backup=None, memory_output=None, next_boot=next_boot,
        )
        version = dict(version='test-old', disk_bytes=manifest['disk_bytes'], root_code_sha256=manifest['root_code_sha256'],
                       root_inputs_sha256=manifest['root_inputs_sha256'])
        boot_img = (
            (self.hooked_android_boot if 'android' in LAYOUT_SYSTEMS[layout] else self.hooked_macos_boot)
            if action == 'update'
            else self.android_boot_bytes
        )
        if action == 'update' and table is None:
            table = installed_table(layout)
        serial = FakeSerial(table or original_table(), boot_img, version=version, fail_backup=fail)
        fb = FakeFastboot(serial)
        app = main.Installer(args, fb, serial, board_toml=self.board_toml, gop_toml=self.gop_toml)
        app.reconnect = app.connect
        app.wait_after_trial_boot = app.wait_ram_session
        return app

    def run_app(self, app):
        with contextlib.redirect_stdout(self.log):
            app.connect()
            getattr(app, app.args.action.replace('-', '_'))()
        if LOG_DIR:
            (LOG_DIR / (self.id().split('.')[-1] + '.log')).write_text(self.log.getvalue())

    def writes(self, app):
        return [c for c in app.channel.commands if ('--setrw' in c or '--delete=' in c or
                '--load-backup=' in c or 'mount -t vfat -o rw' in c)] + [
                c for c in app.fb.commands if 'flash' in c or 'erase' in c]

    def test_recorded_geometry_all_four_layouts(self):
        table = original_table()
        self.assertEqual(validate(table), 'linux-macos')
        self.assertEqual(validate(stock_table()), 'stock')
        expected_class = {
            'macos': 'macos',
            'android-macos': 'macos',
            'linux-macos': 'linux-macos',
            'android-linux-macos': 'linux-macos',
        }
        for layout in LAYOUTS:
            result = plan(table, layout, 50 * GIB)
            self.assertEqual(validate(result), expected_class[layout])
            self.assertEqual(result.part('userdata').first, table.part('userdata').first)
            self.assertEqual(result.part('userdata').guid, table.part('userdata').guid)
            self.assertEqual(result.parts[:14], table.parts[:14])
            self.assertEqual(result.part('userdata').size, 16 * GIB)
            for a, b in zip(result.parts, result.parts[1:]):
                self.assertLess(a.last, b.first)
            self.assertTrue(all(p.first % ALIGN == 0 for p in result.parts[15:]))
            self.assertTrue(all(p.name in main.TYPES for p in result.parts[14:]))
            if 'linux' in LAYOUT_SYSTEMS[layout]:
                linux = sum(p.size for p in result.parts if p.name.startswith('linux_'))
                macos = sum(p.size for p in result.parts if p.name.startswith('macos'))
                self.assertLessEqual(abs(linux - macos), ALIGN * SECTOR)
            else:
                self.assertEqual(result.parts[-1].last, table.last)
        linux_only = replace(table, parts=table.parts[:16] + [replace(table.part('linux_data'), last=table.last)])
        self.assertEqual(validate(linux_only), 'linux')

    def test_every_layout_installs_into_one_macos_partition(self):
        installed = installed_table()
        self.assertEqual(validate(installed), 'linux-macos')
        with self.assertRaisesRegex(ValueError, 'Unrecognized partition layout'):
            validate(earlier_layout_table())
        for layout in LAYOUTS:
            planned = plan(installed, layout, 50 * GIB)
            names = [p.name for p in planned.parts[14:]]
            self.assertEqual(names[-3:], ['macos_esp', 'macos_nvram', MACOS_NAME])
            self.assertEqual(names.count(MACOS_NAME), 1)
            self.assertEqual(planned.part(MACOS_NAME).kind, TYPES[MACOS_NAME])
            self.assertEqual(planned.part(MACOS_NAME).last, installed.last)
            self.assertEqual(planned.part('macos_nvram').size, 8 * 1024 * 1024)
            validate(planned)
        planned = plan(original_table(), 'macos', 50 * GIB)
        wrong_type = replace(planned, parts=[replace(p, kind=TYPES['macos_esp']) if p.name == 'macos_nvram' else p
                                             for p in planned.parts])
        with self.assertRaisesRegex(ValueError, 'Wrong type for macos_nvram'):
            validate(wrong_type)
        bigger_nvram = replace(planned, parts=[
            replace(p, last=p.last + ALIGN) if p.name == 'macos_nvram'
            else replace(p, first=p.first + ALIGN) if p.name == MACOS_NAME else p for p in planned.parts])
        with self.assertRaisesRegex(ValueError, 'Unexpected NVRAM size'):
            validate(bigger_nvram)
        with patch.dict(CFG, macos_gib=planned.part(MACOS_NAME).size // GIB + 1):
            with self.assertRaisesRegex(ValueError, 'Unexpected macOS size'):
                validate(planned)

    def test_a_tablet_of_the_earlier_layout_is_refused_and_an_installed_one_installed_anew(self):
        earlier = earlier_layout_table()
        installed = installed_table()
        self.assertEqual(validate(plan(installed, 'android-linux-macos', 0)), 'linux-macos')
        # Connecting refuses the earlier layout, so inspect, update and install all stop before any write.
        app = self.app(action='inspect', table=earlier)
        with self.assertRaisesRegex(ValueError, 'Unrecognized partition layout'):
            self.run_app(app)
        self.assertFalse(self.writes(app))
        app = self.app(action='update', apply=True, table=earlier)
        with self.assertRaisesRegex(ValueError, 'Unrecognized partition layout'):
            self.run_app(app)
        self.assertFalse(self.writes(app))
        app = self.keep_app('earlier', earlier, self.hooked_android_boot)
        with self.assertRaisesRegex(ValueError, 'Unrecognized partition layout'):
            self.run_app(app)
        self.assertFalse(self.writes(app))
        # An installation over an installed tablet lays out everything after userdata anew, header last.
        app = self.app(apply=True, layout='android-linux-macos', table=installed)
        app.args.work = app.work = self.root / 'installed-install'
        self.run_app(app)
        names = [p.name for p in app.channel.table.parts]
        self.assertEqual(names[-3:], ['macos_esp', 'macos_nvram', MACOS_NAME])
        self.assertEqual(names.count(MACOS_NAME), 1)
        self.assertEqual(app.channel.table.part(MACOS_NAME).last, installed.parts[-1].last)
        self.assertEqual([c[-2] for c in app.fb.commands if 'flash' in c],
                         ['boot_a', 'macos_esp', 'macos_nvram', MACOS_NAME, MACOS_NAME, 'boot_a'])

    def test_keeping_android_and_linux_keeps_the_table(self):
        layout = 'android-linux-macos'
        installed = distinct(installed_table())
        kept = keep_partitions(installed, plan(installed, layout, 0))
        # Every entry bit for bit (geometry, type, name, unique GUID, attributes), and nothing is written.
        self.assertEqual(kept.parts[:19], installed.parts[:19])
        macos = kept.parts[19]
        self.assertEqual((macos.number, macos.first, macos.last, macos.name, macos.kind, macos.guid),
                         (20, installed.parts[19].first, installed.last, MACOS_NAME, TYPES[MACOS_NAME], installed.parts[19].guid))
        self.assertEqual(len(kept.parts), len(installed.parts))
        self.assertEqual(keep_partitions(kept, plan(kept, layout, 0)), installed)
        self.assertIsNone(commands(installed, kept))
        # A plain install rewrites from userdata when it changes (with its identity and flags), and leaves it otherwise.
        stock = stock_table()
        fresh = plan(stock, layout, 0)
        fresh = replace(fresh, parts=fresh.parts[:15] + [replace(p, guid=GUID) for p in fresh.parts[15:]])
        cmd = commands(stock, fresh)
        self.assertEqual([a for a in cmd if a.startswith('--delete=')], ['--delete=15'])
        self.assertIn(f'--partition-guid=15:{stock.part("userdata").guid}', cmd)
        self.assertIn(f'--attributes=15:=:0x{stock.part("userdata").flags}', cmd)
        anew = plan(installed, layout, 0)
        anew = replace(anew, parts=anew.parts[:15] + [replace(p, guid=GUID) for p in anew.parts[15:]])
        self.assertEqual([a for a in commands(installed, anew) if a.startswith('--delete=')],
                         [f'--delete={n}' for n in range(16, 21)])
        # A table where the plan moves anything is refused: another Linux split or Android size (unless given), a stock
        # tablet.
        custom = distinct(plan(original_table(), layout, 0, linux_gib=100))
        self.assertEqual(keep_partitions(custom, plan(custom, layout, 0, linux_gib=100)), custom)
        larger = distinct(plan(original_table(), layout, 0, android_gib=32))
        for table, moved in ((custom, 'partition 17 \\(linux_data\\)'), (larger, 'partition 15 \\(userdata\\)'),
                             (stock_table(), 'partition 15 \\(userdata\\)')):
            with self.subTest(moved=moved), self.assertRaisesRegex(ValueError, 'Keeping Android and Linux needs ' + moved):
                keep_partitions(table, plan(table, layout, 0))

    def test_install_keeping_android_and_linux(self):
        layout = 'android-linux-macos'
        installed = distinct(installed_table())
        # boot_a with this bundle's Stage 0 and UEFI stays as it is; any other is hooked again and trial-booted first.
        for name, table, boot, rehook in (('kept', installed, self.hooked_android_boot, False),
                                          ('rehook', installed, self.android_boot_bytes, True)):
            with self.subTest(name=name):
                self.log = io.StringIO()
                app = self.app(apply=True, layout=layout, table=table, next_boot='linux')
                app.args.keep_android_linux, app.args.erase_android, app.args.execute = True, False, True
                app.args.work = app.work = self.root / ('keep-' + name)
                app.channel.live['boot_a'] = boot
                self.run_app(app)
                final = app.channel.table
                self.assertEqual(final.parts[:19], table.parts[:19])
                self.assertEqual((final.parts[19].first, final.parts[19].last, final.parts[19].name),
                                 (table.parts[19].first, table.last, MACOS_NAME))
                self.assertEqual(len(final.parts), 20)
                gpt = [c for c in app.channel.commands if c.startswith('sgdisk --set-alignment=')]
                self.assertEqual(gpt, [])
                self.assertFalse([c for c in app.fb.commands if 'erase' in c])
                self.assertEqual([c[-2] for c in app.fb.commands if 'flash' in c],
                                 ['boot_a'] * rehook + ['macos_esp', 'macos_nvram', MACOS_NAME, MACOS_NAME] +
                                 ['boot_a'] * rehook)
                self.assertEqual(app.fb.trial_boots, int(rehook))
                if not rehook:
                    self.assertEqual(app.channel.live['boot_a'], boot)
                self.assertIn('installer-device set-next-boot linux', app.channel.commands)
                self.assertNotIn('NEXT Stage', self.log.getvalue())
                self.assertEqual(app.fb.commands[-1], ('reboot',))
                # The rewritten ESP ends with the tablet's identity and the user's menu, after a trial boot too.
                self.assertEqual(app.channel.files['/run/esp/' + identity.FILE], INSTALLED_IDENTITY)
                self.assertEqual(app.channel.files['/run/esp/' + main.MENU], b'# customized unixnu.toml\n')

    def keep_app(self, name, table, boot, layout='android-linux-macos', apply=True):
        app = self.app(apply=apply, layout=layout, table=table)
        app.args.keep_android_linux, app.args.erase_android, app.args.execute = True, False, apply
        app.args.work = app.work = self.root / ('keep-' + name)
        app.channel.live['boot_a'] = boot
        return app

    def test_keeping_android_and_linux_keeps_the_identity_or_refuses(self):
        tablet = identity.pack(bytes.fromhex('8877665544332211'), bytes.fromhex('020000000002'), 'C02ABCDEF2',
                               'C021234567890ABCE')
        # The tablet's identity is written back as it was. Without a menu of the user's, the ESP keeps the bundle's:
        # nothing is written over it.
        self.log = io.StringIO()
        app = self.keep_app('kept', installed_table(), self.hooked_android_boot)
        app.channel.files['/run/esp/' + identity.FILE] = tablet
        del app.channel.files['/run/esp/' + main.MENU]
        self.run_app(app)
        self.assertEqual(app.channel.files['/run/esp/' + identity.FILE], tablet)
        self.assertEqual(identity.unpack(app.channel.files['/run/esp/' + identity.FILE])[:2],
                         (bytes.fromhex('8877665544332211'), bytes.fromhex('020000000002')))
        self.assertEqual((app.work / 'identity/IDENTITY.BIN').read_bytes(), tablet)
        self.assertEqual((app.work / 'kept/IDENTITY.BIN.prev').read_bytes(), tablet)
        self.assertNotIn('/run/esp/' + main.MENU, app.channel.files)
        self.assertNotIn('UPLOAD /run/unixnu.toml', app.channel.commands)
        # Every installation writes an identity: an ESP without a readable one is refused, in the read-only plan
        # too, before any write.
        for name, installed in (('none', None), ('unreadable', b'not an identity')):
            for apply in (False, True):
                with self.subTest(name=name, apply=apply):
                    self.log = io.StringIO()
                    app = self.keep_app(f'{name}-{apply}', installed_table(), self.hooked_android_boot,
                                        apply=apply)
                    if installed is None:
                        del app.channel.files['/run/esp/' + identity.FILE]
                    else:
                        app.channel.files['/run/esp/' + identity.FILE] = installed
                    with self.assertRaisesRegex(ValueError, 'The ESP (has no|holds an unreadable) .*IDENTITY.BIN.*'
                                                            'nothing was written.*resume'):
                        self.run_app(app)
                    self.assertFalse(self.writes(app))
                    self.assertFalse((app.work / 'identity').exists())
        # A version 1 record is not taken either.
        app = self.keep_app('version-1', installed_table(), self.hooked_android_boot)
        app.channel.files['/run/esp/' + identity.FILE] = VERSION_1_IDENTITY
        with self.assertRaisesRegex(ValueError, 'holds an unreadable .*Not a version 2 identity file'):
            self.run_app(app)
        self.assertFalse(self.writes(app))

    def test_keeping_android_and_linux_refuses_to_add_or_drop_android(self):
        # The layout must start the systems boot_a starts: a hooked boot_a with Android and a layout without, or the
        # reverse, is refused before any write.
        for name, boot, layout, refusal in (
                ('drop', self.hooked_android_boot, 'linux-macos', 'holds the Android kernel.*would drop it'),
                ('add', self.hooked_macos_boot, 'android-linux-macos', 'has no Android kernel.*would add it')):
            with self.subTest(name=name):
                app = self.keep_app('android-' + name, installed_table(), boot, layout=layout)
                with self.assertRaisesRegex(ValueError, refusal):
                    self.run_app(app)
                self.assertFalse(self.writes(app))

    def test_resume_a_keeping_installation(self):
        # Stopped after the ESP flash or after the store before its header, resume finishes without an erase, without
        # touching a boot_a it keeps, and writes the kept identity and menu over the rewritten ESP.
        class Reset(Exception):
            pass

        def stop_after(app, step):
            save = app.save_state

            def wrapped():
                save()
                if app.state['completed'][-1:] == [step]:
                    raise Reset()
            app.save_state = wrapped

        for point, step in (('esp', 'flash:macos_esp'), ('store', 'flash:' + MACOS_NAME)):
            with self.subTest(point=point):
                app = self.keep_app('resume-' + point, installed_table(), self.hooked_android_boot)
                stop_after(app, step)
                with self.assertRaises(Reset):
                    self.run_app(app)
                if point == 'esp':
                    # Running the keeping installation anew is refused: the rewritten ESP has no identity yet.
                    again = self.keep_app('resume-again', app.channel.table, self.hooked_android_boot)
                    again.channel.files = dict(app.channel.files)
                    with self.assertRaisesRegex(ValueError, 'has no .*resume'):
                        self.run_app(again)
                    self.assertFalse(self.writes(again))
                resumed = self.app(action='resume', apply=True, layout='android-linux-macos', table=app.channel.table)
                resumed.args.erase_android, resumed.args.execute = False, True
                resumed.args.work = resumed.work = app.work
                resumed.channel.live = dict(app.channel.live)
                resumed.channel.files = dict(app.channel.files)
                with patch.object(main.Installer, 'compose_boot_target', side_effect=AssertionError('composed')):
                    self.run_app(resumed)
                self.assertFalse(resumed.state['rehook_boot'])
                self.assertFalse([c for c in resumed.fb.commands if 'erase' in c])
                self.assertFalse([c for c in resumed.fb.commands if 'flash' in c and c[-2] == 'boot_a'])
                self.assertEqual(resumed.fb.trial_boots, 0)
                self.assertEqual(resumed.channel.live['boot_a'], self.hooked_android_boot)
                self.assertEqual(resumed.channel.files['/run/esp/' + identity.FILE], INSTALLED_IDENTITY)
                self.assertEqual(resumed.channel.files['/run/esp/' + main.MENU], b'# customized unixnu.toml\n')

    def test_system_disk_capacity(self):
        for layout in LAYOUTS:
            capacity = disk_capacity_mib(layout)
            result = subprocess.run(
                [sys.executable, str(REPO / 'tools/installer-pack'), '--layout', layout, '--print-disk-size-mib'],
                check=True, capture_output=True, text=True,
            )
            self.assertEqual(int(result.stdout), capacity)
            # The store of a disk of that size fits the partition, and one MiB more does not.
            plan(original_table(), layout, capacity * 1024 ** 2)
            with self.assertRaisesRegex(ValueError, 'system disk store needs'):
                plan(original_table(), layout, (capacity + 1) * 1024 ** 2)
            self.assertGreater(capacity, CFG['macos_gib'] * 1024)

    def test_install_refuses_a_store_for_another_partition_size(self):
        # The store fits one partition size, the one the bundle was built for; any other is refused before a write.
        def bundle_with(name, store_bytes, sparse_bytes, header_bytes):
            bundle, manifest = self.make_bundle('macos', self.root / name)
            for role, size in (('disk', sparse_bytes), ('disk_header', header_bytes)):
                (bundle / role).write_bytes(sparse_fill_zero(size))
                manifest['files'][role].update(bytes=(bundle / role).stat().st_size, sha256=main.digest(bundle / role))
            manifest['store_bytes'] = store_bytes
            (bundle / 'install.json').write_text(json.dumps(manifest))
            return bundle
        smaller = macos_bytes('macos') - 1024 ** 2
        for bundle, refusal in ((bundle_with('store-differs', smaller, macos_bytes('macos'), smaller),
                                 'System disk store size differs'),
                                (bundle_with('header-differs', smaller, smaller, macos_bytes('macos')),
                                 'System disk store size differs'),
                                (bundle_with('other-partition', smaller, smaller, smaller),
                                 f'This bundle is for a {smaller}-byte macos')):
            with self.subTest(refusal=refusal):
                app = self.app(apply=True, table=stock_table(), bundle=bundle)
                with self.assertRaisesRegex(ValueError, refusal):
                    self.run_app(app)
                self.assertFalse(self.writes(app))
                self.assertFalse([c for c in app.fb.commands if 'flash' in c])

    def test_all_four_layouts_install_single_boot_a_write_and_hook_modes(self):
        for layout in LAYOUTS:
            with self.subTest(layout=layout):
                self.log = io.StringIO()
                start_table = stock_table() if layout in ('macos', 'android-macos') else original_table()
                app = self.app(apply=True, layout=layout, table=start_table)
                app.args.work = app.work = self.root / f'full-{layout}'
                self.run_app(app)
                self.assertTrue((app.work / 'backup/android/boot_a.img').is_file())
                targets = [c[-2] for c in app.fb.commands if 'flash' in c]
                self.assertEqual(targets, ['boot_a', 'macos_esp', 'macos_nvram', MACOS_NAME, MACOS_NAME, 'boot_a'])
                self.assertTrue((app.work / 'nvram-init.sparse').is_file())
                self.assertEqual(logical_size(app.work / 'nvram-init.sparse'), 8 * 1024 * 1024)
                self.assertEqual(app.fb.trial_boots, 1)
                self.assertEqual(app.fb.commands[-1], ('reboot',))

                written_boot = app.channel.live['boot_a']
                self.assertEqual(len(written_boot), BOOT_BYTES)
                self.assertIsNotNone(HOOK['parse_avb_footer'](written_boot))
                meta_pos = written_boot.find(main.STAGE0_META_MAGIC)
                self.assertGreater(meta_pos, 4096)
                have_android = struct.unpack_from('<I', written_boot, meta_pos + 16 + 12)[0]
                want_android = 1 if 'android' in LAYOUT_SYSTEMS[layout] else 0
                self.assertEqual(have_android, want_android)
                if want_android:
                    parsed = HOOK['read_android_v4'](written_boot)
                    self.assertEqual(parsed['kernel'], self.android_kernel)

                # Clean unixnu.toml (without trial erhai-reset-after) is restored on ESP before reboot.
                esp_toml = app.channel.files['/run/esp/EFI/UniXNU/unixnu.toml'].decode('utf-8')
                self.assertNotIn(main.TRIAL_BOOT_ARGS, esp_toml)
                self.assertEqual(esp_toml, app.file('unixnu_toml').read_text(encoding='utf-8'))
                if 'linux' in LAYOUT_SYSTEMS[layout]:
                    self.assertIn('NEXT Stage tools/boot-switch/linux/install', self.log.getvalue())

    def test_android_layout_refuses_modified_init_or_vendor_boot(self):
        for layout in ('android-macos', 'android-linux-macos'):
            for aux in ('init_boot_a', 'vendor_boot_a'):
                with self.subTest(layout=layout, aux=aux):
                    app = self.app(apply=True, layout=layout)
                    app.args.work = app.work = self.root / f'mod-{layout}-{aux}'
                    app.channel.live[aux] = sealed_boot(b'ubuntu-modified-' + aux.encode(), AUX_BYTES)
                    app.channel.files['/dev/disk/by-partlabel/' + aux] = app.channel.live[aux]
                    with self.assertRaisesRegex(ValueError, f'{aux}.*differ from stock Android.*Restore stock Android first'):
                        self.run_app(app)
                    self.assertFalse(self.writes(app))

    def test_parked_installer_carries_the_boot_version_abl_reads(self):
        # As ColorOS 15 A.25's boot (#273): header v4 with os_version 0, the version in the AVB footer.
        version = {'com.android.build.boot.os_version': '15', 'com.android.build.boot.security_patch': '2025-04-01'}
        raw = bytearray(make_v4_android_raw(self.android_kernel))
        struct.pack_into('<I', raw, 16, 0)
        stock, installer = self.root / 'stock-boot.img', self.root / 'installer.img'
        HOOK['seal_boot_image'](bytes(raw), BOOT_BYTES, dict(rollback_index=0, rollback_index_location=4, flags=0, props={
            **version, 'com.android.build.boot.fingerprint': 'OnePlus/OPD2413/OP5D55L1:15'}), AVBTOOL, stock)
        HOOK['seal_boot_image'](b'installer rdinit=/init erhai.installer=1', BOOT_BYTES, None, AVBTOOL, installer)
        app = self.app(apply=True, layout='android-macos', table=stock_table())
        app.args.installer_image = installer
        app.channel.live['boot_a'] = stock.read_bytes()
        parked = []
        run = app.fb.run

        def abl(*args):
            # GetOsVerAndSecPactchLevel for a trial boot: the version properties of the boot vbmeta chained from boot_a,
            # else the started image's header, where 0 is EFI_INVALID_PARAMETER.
            if args[:1] == ('boot',) and main.STAGE0_META_MAGIC in Path(args[1]).read_bytes():
                footer = HOOK['parse_avb_footer'](app.channel.live['boot_a'])
                parked.append(footer['props'])
                if not set(version) <= set(footer['props']) and not struct.unpack_from('<I', Path(args[1]).read_bytes(), 16)[0]:
                    raise subprocess.CalledProcessError(
                        1, args, "FAILED (remote: 'Failed to load/authenticate boot image: Invalid Parameter')")
            return run(*args)

        app.fb.run = abl
        self.run_app(app)
        self.assertEqual(parked, [version])
        self.assertEqual(sha(app.channel.live['boot_a']), main.digest(app.work / 'boot-target.img'))
        resealed = (app.work / 'installer-parked.img').read_bytes()
        size = HOOK['parse_avb_footer'](resealed)['original_size']
        self.assertEqual(resealed[:size], installer.read_bytes()[:size])

    def test_resume_reruns_trial_boot_when_boot_target_changes(self):
        app = self.app(apply=True, layout='macos', table=stock_table())

        class StopBeforeFlash(Exception):
            pass

        def stop_before_flash(boot_target):
            raise StopBeforeFlash()

        app.flash_verified_boot = stop_before_flash
        with self.assertRaises(StopBeforeFlash):
            self.run_app(app)
        self.assertIn('verify-boot:boot_a', app.state['completed'])
        first_sha = app.state['verified_boot_sha256']
        self.assertEqual(first_sha, main.digest(app.work / 'boot-target.img'))

        modified_board = self.root / 'modified-board.toml'
        modified_board.write_text(
            self.board_toml.read_text(encoding='utf-8').replace('sdam_offset = 0x50', 'sdam_offset = 0x68'),
            encoding='utf-8',
        )
        resumed = self.app(action='resume', apply=True, layout='macos', table=app.channel.table, bundle=app.bundle)
        resumed.args.work = app.work
        resumed.work = app.work
        resumed.board_toml = modified_board
        resumed.channel.live = dict(app.channel.live)
        resumed.channel.files = dict(app.channel.files)
        self.run_app(resumed)
        self.assertEqual(resumed.fb.trial_boots, 1)
        new_sha = main.digest(resumed.work / 'boot-target.img')
        self.assertNotEqual(new_sha, first_sha)
        self.assertEqual(resumed.state['verified_boot_sha256'], new_sha)
        self.assertEqual(sha(resumed.channel.live['boot_a']), new_sha)

    def test_trial_boot_failure_and_readback_mismatch_protect_boot_a(self):
        for mode in ('early_crash', 'launcher_hang', 'xnu_hang', 'missing_sdam', 'short_sdam'):
            with self.subTest(mode=mode):
                app = self.app(apply=True, layout='android-macos', table=stock_table())
                app.args.work = app.work = self.root / f'trial-fail-{mode}'
                app.channel.trial_boot_mode = mode
                with self.assertRaisesRegex(ValueError, 'Temporary boot of hooked boot_a did not clear the PMIC SDAM2 guard counters'):
                    self.run_app(app)
                # boot_a was NEVER flashed with boot-target.img; it still holds the parked RAM installer!
                self.assertEqual(app.channel.live['boot_a'], self.installer_bytes)
                self.assertEqual([c[-2] for c in app.fb.commands if 'flash' in c and c[-2] == 'boot_a'], ['boot_a'])
                self.assertIn('installer-device clear-sdam-guard', app.channel.commands)
                self.assertEqual(app.channel.sdam, bytearray(8))
                self.assertNotIn(main.TRIAL_BOOT_ARGS,
                                 app.channel.files['/run/esp/EFI/UniXNU/unixnu.toml'].decode('utf-8'))

        # Trial boot reconnect timeout explains where the tablet stopped and leaves RAM installer in boot_a.
        timed_out = self.app(apply=True, layout='macos', table=stock_table())
        timed_out.args.work = timed_out.work = self.root / 'trial-timeout'
        timed_out.wait_after_trial_boot = lambda timeout=main.TRIAL_RECONNECT_SECONDS: (_ for _ in ()).throw(
            TimeoutError('Installer USB serial did not appear')
        )
        with self.assertRaisesRegex(TimeoutError, '(?s)boot_a was NOT written.*UniXNU menu.*macOS.*RAM installer.*resume'):
            self.run_app(timed_out)
        self.assertEqual(timed_out.channel.live['boot_a'], self.installer_bytes)

        # Corrupted boot_a readback re-parks the RAM installer in boot_a, verifies it, and prints resume command.
        self.log = io.StringIO()
        app = self.app(apply=True, layout='macos', table=stock_table())
        app.args.work = app.work = self.root / 'readback-fail'
        orig_run = app.channel.run
        boot_checks = 0

        def corrupt_second_boot_sha(command, **kw):
            nonlocal boot_checks
            if command == 'sha256sum /dev/disk/by-partlabel/boot_a':
                boot_checks += 1
                if boot_checks == 2:
                    return '0' * 64 + '  /dev/disk/by-partlabel/boot_a'
            return orig_run(command, **kw)

        app.channel.run = corrupt_second_boot_sha
        with self.assertRaisesRegex(ValueError, '(?s)boot_a readback differed.*RAM installer was re-parked and verified.*resume'):
            self.run_app(app)
        self.assertEqual(app.channel.live['boot_a'], self.installer_bytes)
        self.assertEqual([c[-2] for c in app.fb.commands if 'flash' in c and c[-2] == 'boot_a'],
                         ['boot_a', 'boot_a', 'boot_a'])
        self.assertIn('NEXT Retry flashing boot_a with:', self.log.getvalue())

    def test_reset_and_resume_at_each_post_gpt_operation(self):
        # Crash at each post-GPT action boundary plus mid-verify-boot.
        def fast_sensor_pack(text, stage):
            pack = Path(stage) / 'erhai-sensors.pack'
            pack.write_bytes(b'sensor-pack:' + text.encode('utf-8'))
            return pack

        with contextlib.ExitStack() as stack:
            stack.enter_context(patch.object(main.Installer, 'verify_files', return_value=None))
            stack.enter_context(patch.object(sensors, 'build', side_effect=fast_sensor_pack))
            self.addCleanup(stack.pop_all().close)

        class Reset(Exception):
            pass

        for layout in ('macos', 'android-linux-macos'):
            reference = self.app(apply=True, layout=layout)
            events = []

            def instrument(app, crash_at=None):
                active = False
                count = 0

                def bump(tag):
                    nonlocal count
                    if not active:
                        return
                    count += 1
                    if crash_at is None:
                        events.append(tag)
                    elif count == crash_at:
                        raise Reset()

                orig_run = app.channel.run
                orig_fb = app.fb.run
                orig_save = app.save_state

                def wrap_run(command, **kwargs):
                    nonlocal active
                    result = orig_run(command, **kwargs)
                    if str(command).startswith('sgdisk --set-alignment='):
                        active = True
                        bump('after-gpt')
                    return result

                def wrap_fb(*args):
                    result = orig_fb(*args)
                    if args[:1] == ('boot',) and 'boot-target.img' in str(args[1]):
                        bump('mid-verify-boot')
                    return result

                def wrap_save():
                    orig_save()
                    if active and app.state['completed'] and app.state['completed'][-1] != 'flash-boot:boot_a':
                        bump('after-' + app.state['completed'][-1])

                app.channel.run = wrap_run
                app.fb.run = wrap_fb
                app.save_state = wrap_save

            instrument(reference)
            self.run_app(reference)
            self.assertEqual(len(events), 10)
            # The store's header is flashed last, after the rest of the store.
            self.assertEqual(events.index('after-flash-header:' + MACOS_NAME), events.index('after-flash:' + MACOS_NAME) + 1)
            expected_boot = reference.channel.live['boot_a']
            shutil.rmtree(reference.work)
            for point in range(1, len(events) + 1):
                with self.subTest(layout=layout, point=events[point - 1]):
                    app = self.app(apply=True, layout=layout)
                    app.args.work = app.work = self.root / f'resume-{layout}-{point}'
                    instrument(app, point)
                    with self.assertRaises(Reset):
                        self.run_app(app)
                    self.assertEqual(abl_target(app.channel.live['boot_a']), 'installer')
                    resumed = self.app(action='resume', apply=True, layout=layout, table=app.channel.table)
                    resumed.args.work = app.work
                    resumed.work = app.work
                    resumed.channel.live = dict(app.channel.live)
                    resumed.channel.files = dict(app.channel.files)
                    self.run_app(resumed)
                    self.assertEqual(resumed.channel.live['boot_a'], expected_boot)
                    self.assertFalse(any('--delete=' in c for c in resumed.channel.commands))
                    self.assertFalse(any('DOWNLOAD' in c for c in resumed.channel.commands))
                    self.assertEqual(resumed.channel.files['/run/esp/' + sensors.PACK],
                                     (app.work / 'sensors/erhai-sensors.pack').read_bytes())
                    self.assertEqual(resumed.channel.files['/run/esp/' + identity.FILE],
                                     (app.work / 'identity/IDENTITY.BIN').read_bytes())
                    shutil.rmtree(app.work, ignore_errors=True)

    def test_resume_rejects_changed_table_and_bundle(self):
        app = self.app(apply=True, layout='linux-macos')
        self.run_app(app)
        bundle = app.bundle
        manifest = json.loads((bundle / 'install.json').read_text())
        for table in (original_table(), replace(app.channel.table, guid='BAD')):
            resumed = self.app(action='resume', apply=True, layout='linux-macos', table=table, bundle=bundle)
            resumed.work = app.work
            with self.assertRaisesRegex(ValueError, 'Live GPT differs'):
                self.run_app(resumed)
            self.assertFalse(self.writes(resumed))
        # --execute resumes only an installation that keeps Android and Linux.
        resumed = self.app(action='resume', apply=True, layout='linux-macos', table=app.channel.table, bundle=bundle)
        resumed.work = app.work
        resumed.args.erase_android, resumed.args.execute = False, True
        with self.assertRaisesRegex(ValueError, 'resume it with --erase-android'):
            self.run_app(resumed)
        self.assertFalse(self.writes(resumed))
        (bundle / 'install.json').write_text(json.dumps(manifest) + ' ')
        resumed = self.app(action='resume', apply=True, layout='linux-macos', table=app.channel.table, bundle=bundle)
        resumed.work = app.work
        with self.assertRaisesRegex(ValueError, 'original tablet and bundle'):
            self.run_app(resumed)
        self.assertFalse(self.writes(resumed))

    def test_reject_unknown_and_wrong_guids(self):
        table = original_table()
        for bad in (replace(table, sectors=table.sectors + 1),
                    replace(table, parts=[replace(table.parts[0], first=8)] + table.parts[1:]),
                    replace(table, parts=table.parts[:-1] + [replace(table.parts[-1], kind=GUID)]),
                    replace(table, parts=table.parts[:-1] + [replace(table.parts[-1], name='other_data')])):
            with self.assertRaises(ValueError):
                plan(bad, 'linux-macos', 50 * GIB)
        with self.assertRaisesRegex(ValueError, 'system disk store needs'):
            plan(table, 'linux-macos', 400 * GIB)

    def test_unparked_boot_stops_before_the_table_changes(self):
        app = self.app(apply=True, layout='linux-macos')
        run = app.fb.run
        app.fb.run = lambda *args: None if 'flash' in args and args[-2] == 'boot_a' else run(*args)
        with self.assertRaisesRegex(ValueError, 'does not hold the RAM installer'):
            self.run_app(app)
        self.assertFalse(any('--setrw' in c or '--delete=' in c for c in app.channel.commands))

    def test_unreadable_boot_stops_before_the_table_changes(self):
        app = self.app(apply=True, layout='linux-macos')
        run = app.channel.run
        app.channel.run = lambda command, **kw: ("sha256sum: can't open '/dev/disk/by-partlabel/boot_a'\n"
                                                 if command == 'sha256sum /dev/disk/by-partlabel/boot_a' else run(command, **kw))
        with self.assertRaisesRegex(ValueError, 'does not hold the RAM installer'):
            self.run_app(app)
        self.assertFalse(any('--setrw' in c or '--delete=' in c for c in app.channel.commands))

    def test_unsealed_installer_stops_before_any_write(self):
        app = self.app(apply=True, layout='linux-macos')
        app.args.installer_image = self.root / 'unsealed.img'
        app.args.installer_image.write_bytes(b'installer'.ljust(BOOT_BYTES, b'\0'))
        with self.assertRaisesRegex(ValueError, 'must be AVB sealed'):
            self.run_app(app)
        self.assertFalse(self.writes(app))

    def test_rerun_after_parking_refuses_installer_or_stage0_as_android(self):
        first = self.app(apply=True, table=stock_table())
        run = first.channel.run

        def disconnect(command, **kw):
            if command.startswith('blockdev --setrw'):
                raise TimeoutError('Serial response timed out')
            return run(command, **kw)

        first.channel.run = disconnect
        with self.assertRaises(TimeoutError):
            self.run_app(first)
        self.assertEqual(abl_target(first.channel.live['boot_a']), 'installer')
        self.assertEqual(first.channel.table, stock_table())
        originals = {n: (first.work / 'backup/android' / (n + '.img')).read_bytes() for n in main.TRIPLET}

        second = self.app(apply=True, table=stock_table())
        second.args.work = second.work = self.root / 'second'
        second.channel.live = dict(first.channel.live)
        with self.assertRaisesRegex(ValueError, 'RAM installer .* not the original Android boot.*--android-backup'):
            self.run_app(second)
        self.assertFalse(self.writes(second))
        self.assertFalse((second.work / 'backup/android/boot_a.img').exists())

        # Also refuse a stock GPT whose boot_a already carries Stage 0 without --android-backup.
        stage0_live = self.app(apply=True, table=stock_table())
        stage0_live.args.work = stage0_live.work = self.root / 'stage0-on-stock'
        stage0_live.channel.live['boot_a'] = sealed_boot(b'ANDROID!' + main.STAGE0_META_MAGIC, BOOT_BYTES)
        with self.assertRaisesRegex(ValueError, 'already carries Stage 0'):
            self.run_app(stage0_live)
        self.assertFalse(self.writes(stage0_live))

        third = self.app(apply=True, table=stock_table())
        third.args.work = third.work = self.root / 'third'
        third.args.android_backup = first.work / 'backup/android'
        third.channel.live = dict(first.channel.live)
        self.run_app(third)
        for name in main.TRIPLET:
            self.assertEqual((third.work / 'backup/android' / (name + '.img')).read_bytes(), originals[name])

    def test_another_memory_map_stops_before_any_write(self):
        for action, layout in (('install', 'macos'), ('install', 'linux-macos'), ('update', 'linux-macos')):
            with self.subTest(action=action, layout=layout):
                app = self.app(action=action, apply=True, layout=layout, table=stock_table() if layout == 'macos' else None)
                app.args.work = app.work = self.root / f'memory-{action}-{layout}'
                app.channel.files['/sys/firmware/fdt'] = FDT_16
                with self.assertRaisesRegex(ValueError, 'different memory map'):
                    self.run_app(app)
                self.assertFalse(self.writes(app))
                self.assertFalse(app.work.exists())
                self.assertEqual(app.channel.commands[-1], 'DOWNLOAD /sys/firmware/fdt')
        del self.manifest['memory_sha256']
        (self.bundle / 'install.json').write_text(json.dumps(self.manifest))
        with self.assertRaisesRegex(ValueError, 'does not record the memory map'):
            self.run_app(self.app(apply=True, bundle=self.bundle))
        saved = self.root / 'erhai-memory.json'
        main.save_json(saved, memory_record(FDT_16, self.root))
        self.assertEqual(main.memory_identity(json.loads(saved.read_text())),
                         main.memory_identity(memory_record(FDT_16, self.root)))
        self.assertNotEqual(main.memory_identity(memory_record(FDT_16, self.root)),
                            main.memory_identity(memory_record(FDT_12, self.root)))

    def test_stock_backup_without_hard_links(self):
        app = self.app(apply=True, layout='android-macos', table=stock_table())
        originals = dict(app.channel.live)
        with patch.object(os, 'link', side_effect=OSError('hard links not supported')):
            self.run_app(app)
        backup = app.work / 'backup'
        record = json.loads((backup / 'backup.json').read_text())
        self.assertEqual(record['android_source'], 'current-stock-layout')
        for name, data in originals.items():
            current = backup / 'current' / (name + '.img')
            android = backup / 'android' / (name + '.img')
            self.assertFalse(current.samefile(android))
            self.assertEqual(current.read_bytes(), data)
            self.assertEqual(android.read_bytes(), data)
            self.assertEqual(record['android'][name], {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest()})

    def test_stock_backup_refuses_same_size_corruption_before_writes(self):
        app = self.app(apply=True, layout='android-macos', table=stock_table())
        backup = app.work / 'backup'
        copy = shutil.copyfileobj

        def corrupt(src, dst):
            copy(src, dst)
            if Path(dst.name) == backup / 'android/boot_a.img':
                dst.seek(0)
                dst.write(b'X')

        with patch.object(shutil, 'copyfileobj', corrupt), self.assertRaisesRegex(ValueError, 'Incomplete original boot_a backup'):
            self.run_app(app)
        self.assertFalse((backup / 'backup.json').exists())
        self.assertFalse(self.writes(app))

    def test_stock_backup_sync_failure_stops_before_writes(self):
        app = self.app(apply=True, layout='android-macos', table=stock_table())
        backup = app.work / 'backup'
        target = backup / 'android/vendor_boot_a.img'
        sync = os.fsync

        def fail(fd):
            if target.exists() and os.path.samefile(target, fd):
                raise OSError('stock copy sync failed')
            sync(fd)

        with patch.object(os, 'fsync', fail), self.assertRaisesRegex(OSError, 'stock copy sync failed'):
            self.run_app(app)
        self.assertFalse((backup / 'backup.json').exists())
        self.assertFalse(self.writes(app))

    def test_install_with_host_android_backup(self):
        app = self.app(apply=True, layout='linux-macos')
        backup = self.root / 'android-backup'
        backup.mkdir()
        for name, data in app.channel.live.items():
            (backup / (name + '.img')).write_bytes(data)
        app.args.android_backup = backup
        self.run_app(app)
        self.assertNotIn('installer-device android-archive', app.channel.commands)
        for name in main.TRIPLET:
            self.assertEqual((app.args.work / 'backup/android' / (name + '.img')).read_bytes(), (backup / (name + '.img')).read_bytes())

    def test_backup_failure_stops_all_writes(self):
        app = self.app(apply=True, fail=True)
        with self.assertRaisesRegex(ValueError, 'Incomplete boot_a backup'):
            self.run_app(app)
        self.assertFalse(self.writes(app))

    def test_default_install_and_update_read_only(self):
        for layout in LAYOUTS:
            self.log = io.StringIO()
            app = self.app(layout=layout)
            self.run_app(app)
            self.assertFalse(self.writes(app))
            self.assertFalse(app.work.exists())
            self.assertRegex(self.log.getvalue(), r'PLAN .* flash macos_nvram .*nvram-init\.sparse')
        app = self.app(action='update')
        self.run_app(app)
        self.assertFalse(self.writes(app))

    @both_formats
    def test_update_layout_before_writes(self):
        for layout, systems in LAYOUT_SYSTEMS.items():
            sizes = dict(android_gib=16, linux_gib=80) if 'linux' in systems else dict(android_gib=96)
            bundle, manifest = self.make_bundle(layout, self.root / 'candidate', **sizes)
            for apply in (False, True):
                for mismatch in ('Android', 'Stage0 and Android', 'Linux', 'partition size', 'memory map'):
                    with self.subTest(layout=layout, apply=apply, mismatch=mismatch):
                        stage = bundle / 'stage0'
                        stage.write_bytes(b'\xaa' + self.stage0_bytes[1:] if 'Stage0' in mismatch else self.stage0_bytes)
                        manifest['files']['stage0']['sha256'] = main.digest(stage)
                        (bundle / 'install.json').write_text(json.dumps(manifest))
                        app = self.app(action='update', apply=apply, layout=layout, bundle=bundle,
                                       table=installed_table(layout, **sizes))
                        if 'Android' in mismatch:
                            app.channel.live['boot_a'] = (self.hooked_macos_boot if 'android' in systems
                                                          else self.hooked_android_boot)
                        elif mismatch == 'Linux':
                            other = 'macos' if 'linux' in systems else 'linux-macos'
                            app.channel.table = installed_table(other, android_gib=96 if other == 'macos' else 16,
                                                                linux_gib=None if other == 'macos' else 80)
                            self.assertEqual(app.channel.table.part(MACOS_NAME).size, app.manifest['store_bytes'])
                        elif mismatch == 'partition size':
                            app.channel.table = installed_table(layout, android_gib=32)
                        else:
                            app.channel.files['/sys/firmware/fdt'] = FDT_16
                        with self.assertRaisesRegex(ValueError, mismatch.split(' and ')[-1]):
                            self.run_app(app)
                        self.assertFalse(self.writes(app))
                        self.assertFalse(app.work.exists())

    def test_update_preview_reports_rehook(self):
        for changed in (False, True):
            with self.subTest(changed=changed):
                app = self.app(action='update')
                if changed:
                    stage = app.file('stage0')
                    stage.write_bytes(b'\xaa' + self.stage0_bytes[1:])
                    app.manifest['files']['stage0']['sha256'] = main.digest(stage)
                self.log = io.StringIO()
                self.run_app(app)
                self.assertIn('boot_a: ' + ('re-hook required' if changed else 'unchanged'), self.log.getvalue())
                self.assertFalse(self.writes(app))
                self.assertFalse(app.work.exists())

    @both_formats
    def test_update_cli_preview_exit(self):
        for case in ('success', 'gzip', 'identity', 'exit failure', 'inputs', 'root_inputs_sha256', 'root_code_sha256'):
            with self.subTest(case=case):
                app = self.app(action='update', layout='android-linux-macos')
                if case == 'gzip':
                    bad = self.root / 'corrupt.img'
                    HOOK['seal_boot_image'](make_v4_android_raw(b'\x1f\x8btruncated'), BOOT_BYTES, None, AVBTOOL, bad)
                    app.channel.live['boot_a'] = bad.read_bytes()
                elif case == 'identity':
                    app.channel.project_id = 'other'
                elif case in ('inputs', 'exit failure'):
                    app.channel.version['root_inputs_sha256'] = 'b' * 64
                elif case != 'success':
                    del app.channel.version[case]
                if case == 'exit failure':
                    def fail_exit():
                        app.channel.commands.append('reboot-bootloader')
                        raise TimeoutError('lost link')
                    app.channel.reboot_bootloader = fail_exit
                expected = ('compressed kernel' if case == 'gzip' else 'Wrong board' if case == 'identity' else
                            'root_code_sha256' if case == 'root_code_sha256' else 'root_inputs_sha256')
                with patch.object(main, 'Fastboot', return_value=app.fb), patch.object(main, 'Serial', return_value=app.channel), \
                        patch.object(main, 'preflight'), contextlib.redirect_stdout(io.StringIO()) as log, \
                        (contextlib.nullcontext() if case == 'success' else self.assertRaisesRegex(ValueError, expected)):
                    main.cli(['update', '--serial', SERIAL, '--bundle', str(app.bundle), '--work', str(app.work)])
                self.assertEqual('Add --execute' in log.getvalue(), case == 'success')
                self.assertEqual(app.channel.commands.count('reboot-bootloader'), int(case != 'identity'))
                self.assertEqual(app.fb.commands.count(('getvar', 'current-slot')), 1 if case in ('identity', 'exit failure') else 2)
                self.assertEqual(app.channel.commands.count('DOWNLOAD /dev/disk/by-partlabel/boot_a'), int(case in ('success', 'gzip')))
                self.assertFalse(self.writes(app))
                self.assertFalse(app.work.exists())

    @both_formats
    def test_update_keeps_data_and_root_rotates_prev_and_preserves_toml(self):
        app = self.app(action='update', apply=True, layout='android-linux-macos')
        live_boot_before = app.channel.live['boot_a']
        app.channel.files['/run/esp/EFI/UniXNU/Ext4Dxe.efi'] = b'old ext4 dxe'
        self.run_app(app)
        writes = self.writes(app)
        self.assertTrue(writes)
        self.assertNotIn('macos_nvram', str(writes))
        self.assertFalse([c for c in app.fb.commands if MACOS_NAME in c])
        # update never flashes or erases boot_a or any partition via fastboot.
        self.assertFalse(any('flash' in c or 'erase' in c for c in app.fb.commands))
        self.assertEqual(app.channel.live['boot_a'], live_boot_before)
        # Old BOOT.BIN and UniXNU.efi are rotated to .PREV; new payloads and Ext4Dxe.efi are written; unixnu.toml kept.
        self.assertEqual(app.channel.files['/run/esp/EFI/DARWIN/BOOT.PREV.BIN'], b'old payload')
        self.assertEqual(app.channel.files['/run/esp/EFI/DARWIN/BOOT.BIN'], app.file('payload').read_bytes())
        self.assertEqual(app.channel.files['/run/esp/EFI/UniXNU/UniXNU.prev.efi'], b'old unixnu efi')
        self.assertEqual(app.channel.files['/run/esp/EFI/UniXNU/UniXNU.efi'], app.file('uni_xnu_efi').read_bytes())
        self.assertEqual(app.channel.files['/run/esp/EFI/UniXNU/Ext4Dxe.efi'], app.file('ext4_dxe').read_bytes())
        self.assertEqual(app.channel.files['/run/esp/EFI/UniXNU/unixnu.toml'], b'# customized unixnu.toml\n')

        # Missing unixnu.toml on ESP is NOT seeded during update.
        app2 = self.app(action='update', apply=True, layout='macos', bundle=self.bundle)
        app2.args.work = app2.work = self.root / 'update-missing-toml'
        del app2.channel.files['/run/esp/EFI/UniXNU/unixnu.toml']
        self.run_app(app2)
        self.assertNotIn('/run/esp/EFI/UniXNU/unixnu.toml', app2.channel.files)
        self.assertNotIn('menu config added', self.log.getvalue())

        # Post-nvram GPT layout is also accepted by update without touching macos_nvram.
        nvram_table = plan(original_table(), 'android-linux-macos', 8 * GIB)
        nvram_table = replace(nvram_table, parts=[replace(p, guid=GUID) if not p.guid else p for p in nvram_table.parts])
        app3 = self.app(action='update', apply=True, layout='android-linux-macos', table=nvram_table)
        app3.args.work = app3.work = self.root / 'update-with-nvram'
        self.run_app(app3)
        writes3 = self.writes(app3)
        self.assertTrue(writes3)
        self.assertNotIn('macos_nvram', str(writes3))
        self.assertEqual(app3.channel.files['/run/esp/EFI/DARWIN/BOOT.BIN'], app3.file('payload').read_bytes())

    @both_formats
    def test_update_refuses_legacy_boot_a(self):
        # Stock unhooked Android v4 boot_a and legacy direct v2 boot_a are refused.
        legacy_v2_path = self.root / 'legacy-v2.img'
        HOOK['seal_boot_image'](
            HOOK['write_v2_boot'](make_arm64_image(b'legacy-direct'), b'', make_arm64_image(b'dtb'), b'', 0,
                                  (0xA8000000, 0, 0, 0)),
            BOOT_BYTES, None, AVBTOOL, legacy_v2_path,
        )
        legacy_v2 = legacy_v2_path.read_bytes()
        for label, live_boot in (('stock-android', self.android_boot_bytes), ('legacy-v2', legacy_v2)):
            with self.subTest(case=label):
                app = self.app(action='update', apply=True, layout='macos', bundle=self.bundle)
                app.args.work = app.work = self.root / f'refuse-{label}'
                app.channel.live['boot_a'] = live_boot
                app.channel.files['/dev/disk/by-partlabel/boot_a'] = live_boot
                with self.assertRaisesRegex(ValueError, 'does not carry the unified Stage 0 boot image; reinstall'):
                    self.run_app(app)
                self.assertFalse(self.writes(app))

    @both_formats
    def test_update_rehooks_boot_a_when_stage0_or_uefi_changes(self):
        other_shim = make_arm64_image(b'other-bootshim', size=4096, image_size=4096, efi_stub=False)
        other_uefi = HOOK['write_v2_boot'](other_shim, b'', HOOK['ensure_splash_dtb'](FDT_12, 0xFC800000, 0x2B00000),
                                           b'', 0, (0xA8000000, 0, 0, 0))
        bad_stage0 = bytearray(self.stage0_bytes)
        bad_stage0[0] = 0xAA
        cases = (
            ('stage0-macos', 'macos', 'stage0', bytes(bad_stage0)),
            ('uefi-macos', 'macos', 'uefi_esp', other_uefi),
            ('uefi-alm', 'android-linux-macos', 'uefi_esp', other_uefi),
        )
        for label, target_layout, key, replacement in cases:
            with self.subTest(case=label):
                bundle, manifest = self.make_bundle(target_layout, self.root / f'bundle-{label}')
                (bundle / key).write_bytes(replacement)
                manifest['files'][key]['bytes'] = len(replacement)
                manifest['files'][key]['sha256'] = sha(replacement)
                (bundle / 'install.json').write_text(json.dumps(manifest))
                app = self.app(action='update', apply=True, layout=target_layout, bundle=bundle)
                app.args.work = app.work = self.root / f'rehook-{label}'
                live_before = app.channel.live['boot_a']
                self.run_app(app)
                self.assertNotEqual(app.channel.live['boot_a'], live_before)
                flashes = [c for c in app.fb.commands if 'flash' in c]
                self.assertEqual([c[-2] for c in flashes], ['boot_a', 'boot_a'])
                self.assertTrue(any(c and c[0] == 'boot' and c[-1].endswith('boot-target.img')
                                    for c in app.fb.commands))
                self.assertFalse([c for c in app.fb.commands if MACOS_NAME in c])
                self.assertEqual(app.channel.files['/run/esp/EFI/DARWIN/BOOT.PREV.BIN'], b'old payload')
                self.assertEqual(app.channel.files['/run/esp/EFI/DARWIN/BOOT.BIN'], app.file('payload').read_bytes())

    @both_formats
    def test_update_boot_a_rollback_and_readback_failure(self):
        other_shim = make_arm64_image(b'other-bootshim', size=4096, image_size=4096, efi_stub=False)
        other_uefi = HOOK['write_v2_boot'](other_shim, b'', HOOK['ensure_splash_dtb'](FDT_12, 0xFC800000, 0x2B00000),
                                           b'', 0, (0xA8000000, 0, 0, 0))
        bundle, manifest = self.make_bundle('macos', self.root / 'bundle-rollback')
        (bundle / 'uefi_esp').write_bytes(other_uefi)
        manifest['files']['uefi_esp']['bytes'] = len(other_uefi)
        manifest['files']['uefi_esp']['sha256'] = sha(other_uefi)
        (bundle / 'install.json').write_text(json.dumps(manifest))

        # Unhealthy trial boot rolls back both ESP updates and original boot_a.
        app_trial_fail = self.app(action='update', apply=True, layout='macos', bundle=bundle)
        app_trial_fail.args.work = app_trial_fail.work = self.root / 'trial-fail'
        live_before = app_trial_fail.channel.live['boot_a']
        app_trial_fail.channel.trial_boot_mode = 'xnu_hang'
        with self.assertRaisesRegex(ValueError, 'original boot_a and ESP updates were rolled back'):
            self.run_app(app_trial_fail)
        self.assertEqual(app_trial_fail.channel.live['boot_a'], live_before)
        self.assertEqual(app_trial_fail.channel.files['/run/esp/EFI/DARWIN/BOOT.BIN'], b'old payload')
        self.assertEqual([c[-2] for c in app_trial_fail.fb.commands if 'flash' in c], ['boot_a', 'boot_a'])

        # boot_a readback mismatch restores backup boot_a and ESP files, then raises ValueError.
        app_readback_fail = self.app(action='update', apply=True, layout='macos', bundle=bundle)
        app_readback_fail.args.work = app_readback_fail.work = self.root / 'readback-fail'
        orig_ch_run = app_readback_fail.channel.run

        def wrong_readback(command, **kw):
            flashes = [c for c in app_readback_fail.fb.commands if 'flash' in c]
            if command == 'sha256sum /dev/disk/by-partlabel/boot_a' and len(flashes) >= 2:
                return '0' * 64 + '  /dev/disk/by-partlabel/boot_a\n'
            return orig_ch_run(command, **kw)

        app_readback_fail.channel.run = wrong_readback
        with self.assertRaisesRegex(ValueError, 'Updated boot_a readback mismatch; restored original boot_a and ESP'):
            self.run_app(app_readback_fail)
        self.assertEqual(app_readback_fail.channel.live['boot_a'], live_before)
        self.assertEqual(app_readback_fail.channel.files['/run/esp/EFI/DARWIN/BOOT.BIN'], b'old payload')
        flashes = [c[-2] for c in app_readback_fail.fb.commands if 'flash' in c]
        self.assertEqual(flashes, ['boot_a', 'boot_a', 'boot_a'])

        timeout = self.app(action='update', apply=True, bundle=bundle)
        timeout.work = self.root / 'timeout'
        with patch.object(timeout, 'wait_after_trial_boot', side_effect=TimeoutError), \
                self.assertRaisesRegex(TimeoutError, 'boot_a holds the sealed RAM installer'):
            self.run_app(timeout)
        self.assertEqual(timeout.channel.live['boot_a'], self.installer_bytes)
        backup, = (timeout.work / 'update-backup').glob('*/boot_a.img')
        self.assertEqual(backup.read_bytes(), live_before)

    def test_256gb_and_custom_android_linux_allocations(self):
        from layout import DISK_PRESETS
        s512, s256 = DISK_PRESETS[512], DISK_PRESETS[256]
        base = stock_table()
        t_in = replace(base, sectors=s256, last=s256 - 6,
                       parts=base.parts[:-1] + [replace(base.parts[-1], last=s256 - 6)])
        with self.assertRaisesRegex(ValueError, 'linux-gib applies only'):
            plan(t_in, 'macos', 8 * GIB, linux_gib=72)
        t256 = plan(t_in, 'android-linux-macos', 8 * GIB,
                    android_gib=64, linux_gib=72)
        by_name = {p.name: p for p in t256.parts}
        self.assertEqual(by_name['userdata'].size, 64 * GIB)
        self.assertEqual(by_name['linux_rootfs'].size + by_name['linux_data'].size, 72 * GIB)
        self.assertGreater(by_name[MACOS_NAME].size, 0)
        cap_512 = disk_capacity_mib('android-linux-macos', disk_sectors=s512)
        cap_256 = disk_capacity_mib('android-linux-macos', disk_sectors=s256, android_gib=64, linux_gib=72)
        self.assertLess(cap_256, cap_512)
        pack_out = subprocess.run(
            [sys.executable, str(REPO / 'tools/installer-pack'), '--layout', 'macos', '--disk-gib', '256',
             '--print-disk-size-mib'],
            check=True, capture_output=True, text=True,
        )
        self.assertEqual(int(pack_out.stdout.strip()), disk_capacity_mib('macos', disk_sectors=s256))

    @both_formats
    def test_update_changes_the_project_image_and_keeps_data(self):
        for i, before in enumerate(('b' * 64, None)):
            self.manifest['project_sha256'] = 'a' * 64
            (self.bundle / 'install.json').write_text(json.dumps(self.manifest))
            app = self.app(action='update', apply=True, bundle=self.bundle)
            app.args.work = app.work = self.root / f'update-project-{i}'
            if before:
                app.channel.version['project_sha256'] = before
            self.run_app(app)
            writes = self.writes(app)
            self.assertTrue(writes)
            self.assertFalse([c for c in app.fb.commands if MACOS_NAME in c])
            self.assertFalse(app.fb.commands and any('flash' in c or 'erase' in c for c in app.fb.commands))
            self.assertEqual(app.channel.files['/run/esp/EFI/DARWIN/BOOT.BIN'], app.file('payload').read_bytes())
            self.assertEqual(app.channel.files['/run/esp/EFI/DARWIN/VERSION'], app.file('version').read_bytes())
            self.assertIn('Project image: ' + (before or 'none'), self.log.getvalue())

    def test_sensor_pack_equals_the_generator_output(self):
        reference = self.root / 'reference'
        for name, data in REGISTRY.items():
            (reference / 'persist/sensors' / name).parent.mkdir(parents=True, exist_ok=True)
            (reference / 'persist/sensors' / name).write_bytes(data)
        (reference / 'soc0').mkdir()
        for name, data in ANDROID_SOC0.items():
            (reference / 'soc0' / name).write_bytes(data)
        shutil.copytree(sensors.ROM, reference / 'rom', ignore=shutil.ignore_patterns('*.license'))
        subprocess.run([sys.executable, '-I', str(sensors.GENERATOR), '--rom-config', reference / 'rom',
                        '--persist', reference / 'persist/sensors', '--soc0', reference / 'soc0',
                        '--out', reference / 'erhai-sensors.pack'], check=True, capture_output=True)
        expected = (reference / 'erhai-sensors.pack').read_bytes()
        for layout in ('macos', 'linux-macos'):
            app = self.app(apply=True, layout=layout, table=stock_table() if layout == 'macos' else None)
            self.run_app(app)
            self.assertEqual(app.channel.files['/run/esp/' + sensors.PACK], expected)
            self.assertIn('blockdev --setro /dev/disk/by-partlabel/persist', (REPO / 'boot/installer/device').read_text())
            commands = app.channel.commands
            self.assertLess(commands.index('installer-device sensors'), commands.index('sgdisk --backup=/run/gpt.bin /dev/sda'))
            flashes = [c[-2] for c in app.fb.commands if 'flash' in c]
            self.assertEqual(flashes[-1], 'boot_a')

    def test_install_continues_without_a_sensor_pack(self):
        for layout in ('macos', 'linux-macos'):
            with self.subTest(layout=layout):
                self.log = io.StringIO()
                app = self.app(apply=True, layout=layout, table=stock_table() if layout == 'macos' else None)
                app.args.work = app.work = self.root / f'no-sensors-{layout}'
                app.channel.sensors_fail = True
                del app.channel.files['/run/esp/' + sensors.PACK]
                self.run_app(app)
                targets = [c[-2] for c in app.fb.commands if 'flash' in c]
                self.assertEqual(targets, ['boot_a', 'macos_esp', 'macos_nvram', MACOS_NAME, MACOS_NAME, 'boot_a'])
                self.assertIn('device-files:macos_esp', app.state['completed'])
                self.assertNotIn('/run/esp/' + sensors.PACK, app.channel.files)
                self.assertFalse(any('erhai-sensors.pack' in c for c in app.channel.commands))
                self.assertEqual(app.channel.files['/run/esp/' + identity.FILE],
                                 (app.work / 'identity/IDENTITY.BIN').read_bytes())
                log = self.log.getvalue()
                self.assertIn('No sensor pack was built: SOC0 soc_id 639 Sensor read did not finish', log)
                self.assertIn('automatic brightness and automatic rotation stay off', log)
                self.assertIn('WARNING   python3 tools/install update --serial FIXTURE --bundle', log)

    @both_formats
    def test_update_adds_a_missing_sensor_pack(self):
        for fail in (False, True):
            with self.subTest(fail=fail):
                self.log = io.StringIO()
                app = self.app(action='update', apply=True, layout='linux-macos')
                app.args.work = app.work = self.root / f'update-pack-{fail}'
                del app.channel.files['/run/esp/' + sensors.PACK]
                app.channel.sensors_fail = fail
                self.run_app(app)
                self.assertEqual(app.channel.files['/run/esp/EFI/DARWIN/BOOT.BIN'], app.file('payload').read_bytes())
                if fail:
                    self.assertNotIn('/run/esp/' + sensors.PACK, app.channel.files)
                    self.assertIn('No sensor pack was built', self.log.getvalue())
                else:
                    self.assertEqual(app.channel.files['/run/esp/' + sensors.PACK],
                                     (app.work / 'sensors/erhai-sensors.pack').read_bytes())
                self.assertEqual(app.fb.commands[-1], ('reboot',))

    def test_each_installation_generates_its_identity(self):
        kept = []
        for layout in ('macos', 'linux-macos', 'android-linux-macos'):
            app = self.app(apply=True, layout=layout, table=stock_table() if layout == 'macos' else None)
            app.args.work = app.work = self.root / f'identity-{len(kept)}'
            self.run_app(app)
            data = (app.work / 'identity/IDENTITY.BIN').read_bytes()
            self.assertEqual(app.channel.files['/run/esp/' + identity.FILE], data)
            ecid, mac, serial, mlb = identity.unpack(data)
            self.assertEqual(mac[0] & 3, 2)
            self.assertEqual(len(serial), identity.SERIAL_LEN)
            self.assertEqual(len(mlb), identity.MLB_LEN)
            kept.append((ecid, mac, serial, mlb))
        self.assertEqual(len(set(e for e, _, _, _ in kept)), 3)
        self.assertEqual(len(set(m for _, m, _, _ in kept)), 3)
        self.assertEqual(len(set(s for _, _, s, _ in kept)), 3)
        self.assertEqual(len(set(b for _, _, _, b in kept)), 3)

    def test_install_reuses_valid_work_identity(self):
        app = self.app(apply=True, table=stock_table())
        path = app.work / 'identity/IDENTITY.BIN'
        path.parent.mkdir(parents=True)
        data = identity.generate()
        path.write_bytes(data)
        self.run_app(app)
        self.assertEqual(path.read_bytes(), data)
        self.assertEqual(app.channel.files['/run/esp/' + identity.FILE], data)

    def test_install_rejects_invalid_work_identity(self):
        data = identity.generate()
        for case, record, error in (
            ('checksum', data[:-1] + bytes([data[-1] ^ 1]), 'Identity file checksum differs'),
            ('truncated', data[:-1], 'Not a version 2 identity file'),
            ('magic', b'BAD!' + data[4:], 'Not a version 2 identity file'),
        ):
            with self.subTest(case=case):
                app = self.app(apply=True, table=stock_table())
                app.args.work = app.work = self.root / case
                path = app.work / 'identity/IDENTITY.BIN'
                path.parent.mkdir(parents=True)
                path.write_bytes(record)
                with self.assertRaisesRegex(ValueError, error):
                    self.run_app(app)
                self.assertFalse(self.writes(app))
                self.assertEqual(path.read_bytes(), record)

    @both_formats
    def test_update_leaves_the_identity(self):
        # Every installation writes the identity; update neither reads nor rewrites what the ESP holds.
        for case, installed in (('v2', INSTALLED_IDENTITY), ('version-1', VERSION_1_IDENTITY), ('missing', None)):
            with self.subTest(case=case):
                self.log = io.StringIO()
                app = self.app(action='update', apply=True, layout='linux-macos')
                app.args.work = app.work = self.root / f'update-identity-{case}'
                if installed is None:
                    del app.channel.files['/run/esp/' + identity.FILE]
                else:
                    app.channel.files['/run/esp/' + identity.FILE] = installed
                self.run_app(app)
                self.assertEqual(app.channel.files['/run/esp/EFI/DARWIN/BOOT.BIN'], app.file('payload').read_bytes())
                self.assertEqual(app.channel.files.get('/run/esp/' + identity.FILE), installed)
                self.assertFalse(any(identity.FILE in c for c in app.channel.commands))
                self.assertFalse(any('IDENTITY' in c for c in app.channel.commands if c.startswith(('UPLOAD', 'cp '))))
                self.assertNotIn('identity added', self.log.getvalue())
                self.assertNotIn('identity upgraded', self.log.getvalue())
                run, = (app.work / 'update-backup').iterdir()
                self.assertFalse(list(run.glob('IDENTITY*')))
                self.assertFalse((app.work / 'identity').exists())
        # The read-only plan names no identity step.
        self.log = io.StringIO()
        app = self.app(action='update', layout='linux-macos')
        self.run_app(app)
        self.assertNotIn('IDENTITY', self.log.getvalue())
        self.assertFalse(self.writes(app))

    def test_identity_file_layout(self):
        ecid, mac = bytes.fromhex('0102030405060708'), bytes.fromhex('0a0b0c0d0e0f')
        serial, mlb = 'C02ABCDEF1', 'C021234567890ABCD'
        data = identity.pack(ecid, mac, serial, mlb)
        self.assertEqual(len(data), 64)
        self.assertEqual(data[:8], b'DRID\x02\x00\x00\x00')
        self.assertEqual(data[8:22], ecid + mac)
        self.assertEqual(data[22:28], bytes(6))
        self.assertEqual(data[28:38], serial.encode('ascii'))
        self.assertEqual(data[38:55], mlb.encode('ascii'))
        self.assertEqual(data[55:60], bytes(5))
        self.assertEqual(struct.unpack_from('<I', data, 60)[0], zlib.crc32(data[:60]))
        self.assertEqual(identity.unpack(data), (ecid, mac, serial, mlb))
        with self.assertRaisesRegex(ValueError, 'Not a version 2 identity file'):
            identity.unpack(VERSION_1_IDENTITY)
        fresh = identity.generate()
        self.assertEqual(len(fresh), identity.BYTES)
        f_ecid, f_mac, f_serial, f_mlb = identity.unpack(fresh)
        self.assertTrue(any(f_ecid))
        self.assertEqual(f_mac[0] & 3, 2)
        self.assertEqual(len(f_serial), identity.SERIAL_LEN)
        self.assertEqual(len(f_mlb), identity.MLB_LEN)
        # Each installation's identity is its own.
        a_ecid, a_mac, a_serial, a_mlb = identity.unpack(identity.generate())
        self.assertNotEqual(a_ecid, f_ecid)
        self.assertNotEqual(a_mac, f_mac)
        self.assertNotEqual(a_serial, f_serial)
        self.assertNotEqual(a_mlb, f_mlb)

        for bad in (data[:63], data[:20] + b'\xff' + data[21:], b'DRIE' + data[4:]):
            with self.assertRaises(ValueError):
                identity.unpack(bad)
        for bad_ecid, bad_mac, bad_s, bad_m in (
            (bytes(8), bytes.fromhex('020000000001'), serial, mlb),
            (b'\1' * 8, bytes.fromhex('010000000001'), serial, mlb),
            (ecid, mac, 'short', mlb),
            (ecid, mac, 'lowercase1', mlb),
            (ecid, mac, serial, 'BAD-MLB-VALUE1234'),
        ):
            with self.assertRaises(ValueError):
                identity.pack(bad_ecid, bad_mac, bad_s, bad_m)

    def test_update_bundle_rejected_before_connect(self):
        full, _ = self.make_bundle('android-linux-macos')
        bundle = self.update_bundle(full)
        base = ['--serial', SERIAL, '--bundle', str(bundle), '--work', str(self.root / 'work')]

        def refused(argv, reason):
            with patch.object(main.Installer, 'connect') as connect, self.assertRaisesRegex(ValueError, reason):
                main.cli(argv)
            connect.assert_not_called()

        for action in ([], ['install'], ['install', '--keep-android-linux'], ['resume'], ['inspect'],
                       ['restore-android', '--backup', str(self.root)], ['update', '--installer-image', 'other']):
            with self.subTest(action=action):
                refused([*action, *base], 'requires update')
        manifest = bundle / 'install.json'
        original = manifest.read_text()
        version = bundle / 'VERSION'
        before = version.read_text()
        for key in ('version', 'disk_bytes', 'root_code_sha256', 'root_inputs_sha256', 'memory_sha256', 'project_sha256'):
            for target in ('manifest', 'version', 'both', 'mismatch', 'invalid'):
                with self.subTest(key=key, target=target):
                    m, v = json.loads(original), json.loads(before)
                    m['project_sha256'] = v['project_sha256'] = 'b' * 64
                    if target == 'invalid':
                        m[key] = v[key] = {'version': ' ', 'disk_bytes': True}.get(key, 'z' * 64)
                    elif target == 'mismatch':
                        v[key] = {'version': 'other', 'disk_bytes': 1}.get(key, 'f' * 64)
                    else:
                        if target != 'manifest':
                            del v[key]
                        if target != 'version':
                            del m[key]
                    version.write_text(json.dumps(v))
                    m['files']['version'].update(sha256=main.digest(version), bytes=version.stat().st_size)
                    manifest.write_text(json.dumps(m))
                    if key == 'project_sha256' and target == 'both':
                        with patch.object(main.Installer, 'connect', side_effect=StopIteration), self.assertRaises(StopIteration):
                            main.cli(['update', *base])
                    else:
                        refused(['update', *base], key)
        version.write_text(before)
        for case in ('unknown', 'ext4_dxe', 'extra', 'name', 'size', 'digest', 'store'):
            with self.subTest(case=case):
                m = json.loads(original)
                files = m['files']
                if case == 'unknown':
                    m['format'] = 'update-2'
                elif case == 'ext4_dxe':
                    del files['ext4_dxe']
                elif case == 'extra':
                    files['disk'] = files['payload']
                elif case == 'name':
                    files['payload']['name'] = './BOOT.BIN'
                elif case == 'size':
                    files['installer']['bytes'] += 1
                elif case == 'store':
                    m['store_bytes'] = 0
                else:
                    files['installer']['sha256'] = '0' * 64
                manifest.write_text(json.dumps(m))
                refused(['update', *base], 'format|roles|Expected|size|digest')
        manifest.write_text(original)
        payload = bundle / 'BOOT.BIN'
        payload.write_bytes(b'?' * payload.stat().st_size)
        refused(['update', *base, '--execute'], 'payload digest')
        payload.unlink()
        refused(['update', *base], 'Missing payload')
        (full / 'disk').unlink()
        refused(['update', '--serial', SERIAL, '--bundle', str(full)], 'Missing disk')

    def test_update_hashes_only_what_it_uses(self):
        full, manifest = self.make_bundle('android-linux-macos')
        hashed = []
        digest = main.digest

        def record(path):
            hashed.append(Path(path).name)
            return digest(path)

        for bundle in (full, self.update_bundle(full)):
            (bundle / '.DS_Store').touch()
            with self.subTest(bundle=bundle.name), patch.object(main, 'digest', record), \
                    patch.object(main.Installer, 'connect', side_effect=StopIteration), self.assertRaises(StopIteration):
                main.cli(['update', '--serial', SERIAL, '--bundle', str(bundle), '--work', str(self.root / 'work'),
                          '--execute'])
        self.assertTrue(hashed)
        self.assertFalse({manifest['files'][role]['name'] for role in ('disk', 'disk_header', 'esp')} & set(hashed))

    @both_formats
    def test_update_allocations_and_changed_files(self):
        from layout import DISK_PRESETS
        layout = 'android-linux-macos'
        for gb, sectors in DISK_PRESETS.items():
            for sizes in ({}, dict(android_gib=32, linux_gib=80)):
                with self.subTest(gb=gb, sizes=sizes):
                    stock = stock_table()
                    table = replace(stock, sectors=sectors, last=sectors - 6,
                                    parts=stock.parts[:-1] + [replace(stock.parts[-1], last=sectors - 6)])
                    table = plan(table, layout, 0, **sizes)
                    table = replace(table, parts=[replace(p, guid=GUID) for p in table.parts])
                    bundle, _ = self.make_bundle(layout, disk_sectors=sectors, **sizes)
                    app = self.app(action='update', apply=True, layout=layout, table=table, bundle=bundle)
                    app.work = self.root / f'changed-{gb}-{len(sizes)}'
                    for role in ('uni_xnu_efi', 'ext4_dxe'):
                        name = main.update_files(layout)[role]
                        app.channel.files['/run/esp/EFI/UniXNU/' + name] = app.file(role).read_bytes()
                    self.run_app(app)
                    self.assertEqual([c for c in app.channel.commands if c.startswith('UPLOAD ')],
                                     ['UPLOAD /run/BOOT.BIN.NEW', 'UPLOAD /run/VERSION.NEW'])
                    self.assertEqual(app.channel.files['/run/esp/' + identity.FILE], INSTALLED_IDENTITY)
                    self.assertEqual(app.channel.files['/run/esp/' + main.MENU], b'# customized unixnu.toml\n')
                    self.assertFalse(any('flash' in c or 'erase' in c for c in app.fb.commands))

    def test_installer_pack_native_stages_esp_for_macos_and_linux_layouts(self):
        pack_dir = self.root / 'pack-src'
        (pack_dir / 'esp-files/EFI/UniXNU').mkdir(parents=True)
        (pack_dir / 'esp-files/EFI/UniXNU/UniXNU.efi').write_bytes(b'unixnu-efi-binary')
        (pack_dir / 'esp-files/EFI/UniXNU/Ext4Dxe.efi').write_bytes(b'ext4-dxe-binary')
        stage0 = pack_dir / 'stage0.bin'
        stage0.write_bytes(self.stage0_bytes)
        uefi_esp = pack_dir / 'uefi-esp.img'
        uefi_esp.write_bytes(self.uefi_esp_bytes)
        installer_img = pack_dir / 'installer.img'
        installer_img.write_bytes(self.installer_bytes)
        mem_map = pack_dir / 'erhai-memory.json'
        main.save_json(mem_map, memory_record(FDT_12, pack_dir))

        for layout in ('macos', 'android-linux-macos'):
            out_dir = self.root / f'packed-{layout}'
            out_dir.mkdir()
            esp_dir = out_dir / 'esp-files'
            (esp_dir / 'EFI/UniXNU').mkdir(parents=True)
            shutil.copyfile(pack_dir / 'esp-files/EFI/UniXNU/UniXNU.efi', esp_dir / 'EFI/UniXNU/UniXNU.efi')
            if 'linux' in LAYOUT_SYSTEMS[layout]:
                shutil.copyfile(pack_dir / 'esp-files/EFI/UniXNU/Ext4Dxe.efi', esp_dir / 'EFI/UniXNU/Ext4Dxe.efi')
            disk = out_dir / 'disk.img'
            with disk.open('wb') as stream:
                stream.truncate(disk_capacity_mib(layout) * 1024 ** 2)
                stream.seek(5 * 4096)
                stream.write(b'apfs')
            # BOOT.BIN with no kernel or device tree, and the empty seed of this disk as its RAM disk.
            seed = struct.pack('<8sIIQQ', b'DBRDISK1', 1, 4096, disk.stat().st_size, 0)
            payload = out_dir / 'BOOT.BIN'
            payload.write_bytes(struct.pack('<4I1024s', 0, 0, len(seed), 0, b'') + seed)
            subprocess.run([
                sys.executable, str(REPO / 'tools/installer-pack'),
                '--native', '--inputs', str(pack_dir), '--output', str(out_dir),
                '--layout', layout, '--version', '0.4.0-test', '--disk', str(disk),
                '--root-code-sha256', 'c' * 64, '--root-inputs-sha256', 'a' * 64,
                '--payload', str(payload), '--esp-files', str(esp_dir),
                '--stage0', str(stage0), '--uefi-esp', str(uefi_esp),
                '--installer-image', str(installer_img), '--memory-map', str(mem_map),
            ], check=True, capture_output=True, text=True)
            manifest = json.loads((out_dir / 'install.json').read_text())
            self.assertEqual(manifest['format'], 2)
            self.assertEqual(manifest['layout'], layout)
            self.assertEqual('ext4_dxe' in manifest['files'], 'linux' in LAYOUT_SYSTEMS[layout])
            self.assertEqual((manifest['disk_bytes'], manifest['store_bytes']), (disk.stat().st_size, macos_bytes(layout)))
            self.assertEqual(logical_size(out_dir / 'disk.sparse'), macos_bytes(layout))
            # The store: a cleared header block, the bitmap and the one page that holds data; the header in an image of its own,
            # flashed after it, spanning the partition as well.
            store = (out_dir / 'disk.sparse').read_bytes()
            self.assertEqual(store[40:40 + 4096], bytes(4096))
            self.assertEqual(manifest['files']['disk_header']['name'], 'disk-header.sparse')
            header = (out_dir / 'disk-header.sparse').read_bytes()
            self.assertEqual(logical_size(out_dir / 'disk-header.sparse'), macos_bytes(layout))
            self.assertEqual(header[40:48], b'SHNGDATA')
            flags, _, present = struct.unpack_from('<IIQ', header, 40 + 64 + 8)
            self.assertEqual((flags, present), (5, 1))
            version = json.loads((out_dir / 'VERSION').read_text())
            self.assertEqual(version['disk_bytes'], disk.stat().st_size)
            self.assertEqual((version['root_code_sha256'], version['root_inputs_sha256']), ('c' * 64, 'a' * 64))
            self.assertNotIn('project_sha256', version)
            listing = subprocess.check_output(['mdir', '-b', '-i', str(out_dir / 'esp.fat'), '::/EFI/UniXNU'], text=True)
            self.assertIn('UniXNU.efi', listing)
            self.assertIn('unixnu.toml', listing)
            self.assertEqual('Ext4Dxe.efi' in listing, 'linux' in LAYOUT_SYSTEMS[layout])
            # A disk built for another allocation, or a BOOT.BIN built for another disk, is not packed.
            command = [sys.executable, str(REPO / 'tools/installer-pack'), '--native', '--inputs', str(pack_dir),
                       '--layout', layout, '--version', '0.4.0-test', '--root-code-sha256', 'c' * 64,
                       '--root-inputs-sha256', 'a' * 64, '--esp-files', str(esp_dir), '--stage0', str(stage0),
                       '--uefi-esp', str(uefi_esp), '--installer-image', str(installer_img), '--memory-map', str(mem_map)]
            light = self.root / f'update-{layout}'
            pack = runpy.run_path(str(REPO / 'tools/installer-pack'))
            argv = [*command[1:], '--output', str(light), '--disk', str(disk), '--payload', str(payload)]
            with patch.object(sys, 'argv', [*argv, '--update-only']), \
                    patch.object(pack['system_disk'], 'store_image', side_effect=AssertionError), \
                    patch.object(pack['system_disk'], 'store_header_image', side_effect=AssertionError), \
                    patch.object(subprocess, 'run', side_effect=AssertionError), \
                    patch.object(menu_config, 'generate_unixnu_toml', side_effect=AssertionError):
                pack['main']()
            update = json.loads((light / 'install.json').read_text())
            self.assertEqual(update['format'], 'update-1')
            roles = set(manifest['files']) - {'disk', 'disk_header', 'esp', 'unixnu_toml'}
            self.assertEqual(update['files'], {role: manifest['files'][role] for role in roles})
            self.assertEqual({p.name for p in light.iterdir()}, {'install.json'} | {manifest['files'][r]['name'] for r in roles})
            self.assertEqual((light / 'VERSION').read_bytes(), (out_dir / 'VERSION').read_bytes())
            app = self.app(action='update', layout=layout, bundle=light)
            with patch.object(main, 'Fastboot', return_value=app.fb), patch.object(main, 'Serial', return_value=app.channel), \
                    patch.object(main, 'preflight'), contextlib.redirect_stdout(self.log):
                main.cli(['update', '--serial', SERIAL, '--bundle', str(light), '--work', str(app.work)])
            self.assertFalse(self.writes(app))
            self.assertIn('reboot-bootloader', app.channel.commands)
            for flag in ([], ['--update-only']):
                docker = [a for a in argv if a != '--native'] + flag
                docker[docker.index('--output') + 1] = str(self.root / f'docker-{layout}-{len(flag)}')
                with patch.object(sys, 'argv', docker), patch.object(subprocess, 'run') as run, \
                        patch.dict(pack['main'].__globals__, root_code=lambda _: 'c' * 64, recorded_inputs=lambda *_: 'a' * 64):
                    run.return_value.returncode = 0
                    pack['main']()
                native = run.call_args.args[0]
                self.assertIn('--native', native)
                self.assertEqual('--update-only' in native, bool(flag))
            other = out_dir / 'other.img'
            with other.open('wb') as stream:
                stream.truncate(disk.stat().st_size + 1024 ** 2)
            refused = subprocess.run([*command, '--output', str(self.root / f'other-{layout}'), '--disk', str(other),
                                      '--payload', str(payload)], capture_output=True, text=True)
            self.assertNotEqual(refused.returncode, 0)
            self.assertIn(f'its system disk must be {disk_capacity_mib(layout)} MiB', refused.stderr)
            seed = struct.pack('<8sIIQQ', b'DBRDISK1', 1, 4096, other.stat().st_size, 0)
            other_payload = out_dir / 'other.bin'
            other_payload.write_bytes(struct.pack('<4I1024s', 0, 0, len(seed), 0, b'') + seed)
            refused = subprocess.run([*command, '--output', str(self.root / f'other-{layout}'), '--disk', str(disk),
                                      '--payload', str(other_payload)], capture_output=True, text=True)
            self.assertNotEqual(refused.returncode, 0)
            self.assertIn('BOOT.BIN does not carry the empty seed of this system disk', refused.stderr)
            self.assertFalse((self.root / f'other-{layout}').exists())

    def test_execute_switch(self):
        base = ['--serial', SERIAL, '--bundle', str(self.bundle), '--work', str(self.root / 'cli')]
        for argv in (['update', *base, '--execute'], ['install', *base, '--keep-android-linux', '--execute'],
                     ['resume', *base, '--execute']):
            with patch.object(main, 'Installer') as installer:
                main.cli(argv)
            self.assertTrue(installer.call_args[0][0].execute)
            self.assertFalse(installer.call_args[0][0].erase_android)
        for argv in (['install', *base, '--execute'], ['inspect', *base, '--execute'],
                     ['install', *base, '--keep-android-linux', '--erase-android'],
                     ['update', *base, '--keep-android-linux', '--execute'], ['update', *base, '--erase-android']):
            with self.assertRaises(SystemExit), contextlib.redirect_stderr(io.StringIO()):
                main.cli(argv)

    def test_next_boot_install_resume_preview_and_validation(self):
        def record_timeline(app):
            events = []
            orig_run = app.channel.run
            orig_reboot = app.channel.reboot_bootloader
            orig_fb = app.fb.run

            def wrap_run(command, **kw):
                events.append(('serial', command))
                return orig_run(command, **kw)

            def wrap_reboot():
                events.append(('serial', 'reboot-bootloader'))
                return orig_reboot()

            def wrap_fb(*args):
                events.append(('fb', tuple(map(str, args))))
                return orig_fb(*args)

            app.channel.run = wrap_run
            app.channel.reboot_bootloader = wrap_reboot
            app.fb.run = wrap_fb
            return events

        for layout, target, expected_pair in (
            ('android-linux-macos', 'linux', bytearray(b'\x03\xfc')),
            ('android-macos', 'android', bytearray(b'\x01\xfe')),
        ):
            with self.subTest(layout=layout, target=target):
                self.log = io.StringIO()
                app = self.app(apply=True, layout=layout, next_boot=target)
                app.args.work = app.work = self.root / f'next-boot-{layout}-{target}'
                events = record_timeline(app)
                self.run_app(app)
                flash_boot_idx = max(
                    i for i, e in enumerate(events) if e[0] == 'fb' and 'flash' in e[1] and 'boot_a' in e[1]
                )
                readback_idx = max(
                    i for i, e in enumerate(events) if e == ('serial', 'sha256sum /dev/disk/by-partlabel/boot_a')
                )
                set_idx = events.index(('serial', f'installer-device set-next-boot {target}'))
                reboot_bl_idx = max(i for i, e in enumerate(events) if e == ('serial', 'reboot-bootloader'))
                reboot_idx = max(i for i, e in enumerate(events) if e == ('fb', ('reboot',)))
                self.assertLess(flash_boot_idx, readback_idx)
                self.assertLess(readback_idx, set_idx)
                self.assertLess(set_idx, reboot_bl_idx)
                self.assertLess(reboot_bl_idx, reboot_idx)
                self.assertEqual(app.channel.sdam[:2], expected_pair)
                self.assertEqual(app.channel.sdam[2:], bytearray(6))
                esp_toml = app.channel.files['/run/esp/EFI/UniXNU/unixnu.toml'].decode('utf-8')
                self.assertIn('default = "macos"', esp_toml)

        # Without --next-boot, no set-next-boot command is sent and request bytes stay zero.
        no_next = self.app(apply=True, layout='android-linux-macos')
        no_next.args.work = no_next.work = self.root / 'no-next-boot'
        self.run_app(no_next)
        self.assertFalse(any('set-next-boot' in c for c in no_next.channel.commands))
        self.assertEqual(no_next.channel.sdam[:2], bytearray(2))

        # Resume flows: preview and apply with --next-boot linux when layout defaults to 'macos' on CLI.
        class StopBeforeFlash(Exception):
            pass

        partial = self.app(apply=True, layout='android-linux-macos')
        partial.args.work = partial.work = self.root / 'resume-next-boot'
        partial.flash_verified_boot = lambda boot_target: (_ for _ in ()).throw(StopBeforeFlash())
        with self.assertRaises(StopBeforeFlash):
            self.run_app(partial)

        self.log = io.StringIO()
        prev_resume = self.app(
            action='resume', apply=False, layout='macos',
            table=partial.channel.table, bundle=partial.bundle, next_boot='linux',
        )
        prev_resume.args.work = prev_resume.work = partial.work
        self.run_app(prev_resume)
        self.assertIn('PLAN installer-device set-next-boot linux', self.log.getvalue())
        self.assertFalse(self.writes(prev_resume))

        resumed = self.app(
            action='resume', apply=True, layout='macos',
            table=partial.channel.table, bundle=partial.bundle, next_boot='linux',
        )
        resumed.args.work = resumed.work = partial.work
        resumed.channel.live = dict(partial.channel.live)
        resumed.channel.files = dict(partial.channel.files)
        resumed_events = record_timeline(resumed)
        self.run_app(resumed)
        readback_idx = max(
            i for i, e in enumerate(resumed_events) if e == ('serial', 'sha256sum /dev/disk/by-partlabel/boot_a')
        )
        set_idx = resumed_events.index(('serial', 'installer-device set-next-boot linux'))
        reboot_idx = max(i for i, e in enumerate(resumed_events) if e == ('fb', ('reboot',)))
        self.assertLess(readback_idx, set_idx)
        self.assertLess(set_idx, reboot_idx)
        self.assertEqual(resumed.channel.sdam[:2], bytearray(b'\x03\xfc'))

        # Resume rejects --next-boot for a system not present in the saved layout without writing.
        macos_done = self.app(apply=True, layout='macos', table=stock_table())
        macos_done.args.work = macos_done.work = self.root / 'macos-done'
        self.run_app(macos_done)
        bad_resume = self.app(
            action='resume', apply=True, layout='macos',
            table=macos_done.channel.table, bundle=macos_done.bundle, next_boot='linux',
        )
        bad_resume.args.work = bad_resume.work = macos_done.work
        with self.assertRaisesRegex(ValueError, 'not in layout macos'):
            self.run_app(bad_resume)
        self.assertFalse(self.writes(bad_resume))

        # Read-only install preview prints set-next-boot only when --next-boot is given.
        self.log = io.StringIO()
        prev_with = self.app(apply=False, layout='linux-macos', next_boot='linux')
        self.run_app(prev_with)
        self.assertIn('PLAN installer-device set-next-boot linux', self.log.getvalue())
        self.assertFalse(self.writes(prev_with))
        self.assertFalse(any('set-next-boot' in c for c in prev_with.channel.commands))

        self.log = io.StringIO()
        prev_without = self.app(apply=False, layout='linux-macos')
        self.run_app(prev_without)
        self.assertNotIn('set-next-boot', self.log.getvalue())

        # Layout rejection in Installer.install() before any writes.
        for layout, bad_target in (
            ('macos', 'linux'),
            ('macos', 'android'),
            ('linux-macos', 'android'),
            ('android-macos', 'linux'),
        ):
            with self.subTest(reject_layout=layout, bad_target=bad_target):
                bad_app = self.app(apply=True, layout=layout, next_boot=bad_target)
                bad_app.args.work = bad_app.work = self.root / f'bad-{layout}-{bad_target}'
                with self.assertRaisesRegex(ValueError, f'not in layout {layout}'):
                    self.run_app(bad_app)
                self.assertFalse(self.writes(bad_app))

        # CLI validation: reject invalid layout/action/target combinations, accept valid install/resume.
        base = ['--serial', SERIAL, '--bundle', str(self.bundle), '--work', str(self.root / 'cli-nb')]
        for argv in (
            ['install', *base, '--layout', 'macos', '--next-boot', 'linux'],
            ['install', *base, '--layout', 'macos', '--next-boot', 'android'],
            ['install', *base, '--layout', 'linux-macos', '--next-boot', 'android'],
            ['install', *base, '--layout', 'android-macos', '--next-boot', 'linux'],
            ['update', *base, '--next-boot', 'macos'],
            ['inspect', *base, '--next-boot', 'macos'],
            ['restore-android', '--serial', SERIAL, '--installer-image', str(self.bundle / 'installer'),
             '--backup', str(self.root / 'cli-bk'), '--next-boot', 'macos'],
            ['install', *base, '--layout', 'android-linux-macos', '--next-boot', 'menu'],
        ):
            with self.subTest(bad_cli=argv):
                with self.assertRaises(SystemExit), contextlib.redirect_stderr(io.StringIO()):
                    main.cli(argv)

        for argv in (
            ['install', *base, '--layout', 'android-linux-macos', '--next-boot', 'linux'],
            ['resume', *base, '--next-boot', 'linux'],
        ):
            with self.subTest(good_cli=argv):
                with patch.object(main, 'Installer') as installer:
                    main.cli(argv)
                self.assertEqual(installer.call_args[0][0].next_boot, 'linux')

    def test_update_cannot_match_absent_identities(self):
        for key in ('root_code_sha256', 'root_inputs_sha256'):
            for apply in (False, True):
                with self.subTest(key=key, apply=apply):
                    app = self.app(action='update', apply=apply)
                    del app.channel.version[key]
                    app.manifest[key] = None
                    with self.assertRaisesRegex(ValueError, key):
                        self.run_app(app)
                    self.assertFalse(self.writes(app))

    @both_formats
    def test_update_matches_the_system_by_code_inputs_and_size(self):
        same = dict(disk_bytes=self.manifest['disk_bytes'], root_code_sha256='c' * 64, root_inputs_sha256='a' * 64)
        cases = [(same, None),
                 (dict(same, root_inputs_sha256='b' * 64), 'built from other inputs'),
                 (dict(same, root_code_sha256='d' * 64), 'programs on the installed system volume differ'),
                 (dict(same, disk_bytes=self.manifest['disk_bytes'] + 1024 ** 2), 'another size'),
                 (dict(root_sha256='e' * 64, data_bytes=8 * GIB), 'another size')]
        for i, (installed, refusal) in enumerate(cases):
            with self.subTest(installed=installed):
                app = self.app(action='update', apply=True, bundle=self.bundle)
                app.args.work = app.work = self.root / f'update-code-{i}'
                app.channel.version = dict(installed, version='test-old')
                if refusal:
                    with self.assertRaisesRegex(ValueError, refusal + '.*install anew'):
                        self.run_app(app)
                    self.assertFalse(self.writes(app))
                else:
                    self.run_app(app)
                    self.assertEqual(app.channel.files['/run/esp/EFI/DARWIN/BOOT.BIN'], app.file('payload').read_bytes())

    def test_root_code_identity(self):
        pack = runpy.run_path(str(REPO / 'tools/installer-pack'))
        root = self.root / 'volumes/disk.img'
        root.parent.mkdir()
        root.write_bytes(b'apfs')
        records = [dict(path='/image/OS/b', cpu=1, subtype=2, filetype=2, hash_type=2, cdhash='11'),
                   dict(path='/image/OS/a', cpu=1, subtype=3, filetype=2, hash_type=2, cdhash='22'),
                   dict(path='/image/OS/a', cpu=1, subtype=2, filetype=6, hash_type=2, cdhash='33')]
        st = root.stat()
        inventory = root.parent / 'root-inventory.json'
        inventory.write_text(json.dumps(dict(root_stat=[st.st_dev, st.st_ino, st.st_size, st.st_mtime_ns],
                                            root_platform=sys.platform,
                                            root_sha256=hashlib.sha256(root.read_bytes()).hexdigest(), records=records)))
        expected = hashlib.sha256(json.dumps([records[2], records[1], records[0]], sort_keys=True,
                                             separators=(',', ':')).encode()).hexdigest()
        self.assertEqual(pack['root_code'](root), expected)
        os.utime(root, ns=(st.st_atime_ns, st.st_mtime_ns + 1))
        with self.assertRaisesRegex(ValueError, 'does not describe this disk.img'):
            pack['root_code'](root)
        if sys.platform == 'darwin':
            root.write_bytes(b'APFS')
            os.utime(root, ns=(st.st_atime_ns, st.st_mtime_ns))
            with self.assertRaisesRegex(ValueError, 'does not describe this disk.img'):
                pack['root_code'](root)

    def test_restore_and_readonly_restore(self):
        app = self.app(apply=True)
        self.run_app(app)
        after = app.channel.table
        for apply in (False, True):
            restore = self.app(action='restore-android', apply=apply, table=after)
            restore.args.backup = app.work / 'backup'
            restore.channel.before = original_table()
            self.run_app(restore)
            if not apply:
                self.assertFalse(self.writes(restore))
            else:
                self.assertEqual(restore.channel.table, original_table())
                self.assertEqual([c[-2] for c in restore.fb.commands if 'flash' in c],
                                 ['boot_a', 'init_boot_a', 'vendor_boot_a', 'boot_a'])

    def test_accepts_opd2415_project_id_and_rejects_unknown(self):
        for pid in ('24926', '24976'):
            with self.subTest(project_id=pid):
                app = self.app(action='inspect', apply=False)
                app.channel.project_id = pid
                self.run_app(app)
                self.assertFalse(self.writes(app))
        bad = self.app(action='inspect', apply=False)
        bad.channel.project_id = '99999'
        with self.assertRaisesRegex(ValueError, 'Wrong board project ID'):
            self.run_app(bad)
        self.assertFalse(self.writes(bad))


class ZeroImage(unittest.TestCase):
    def test_zero_image_fills_entire_partition_with_zeros(self):
        with tempfile.TemporaryDirectory() as directory:
            image = Path(directory) / 'nvram.sparse'
            partition = 8 * 1024 * 1024
            zero_image(image, partition)
            raw = image.read_bytes()
            self.assertEqual(len(raw), 44)
            self.assertEqual(logical_size(image), partition)
            self.assertEqual(struct.unpack_from('<I', raw, 20)[0], 1)
            kind, _, count, size, fill = struct.unpack_from('<HHIII', raw, 28)
            self.assertEqual((kind, count, size, fill), (0xCAC2, partition // 4096, 16, 0))
            for bad in (0, 4097):
                with self.assertRaises(ValueError):
                    zero_image(image, bad)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--recorded-gpt', type=Path, help='Private sgdisk/lsblk capture; never copied into source')
    parser.add_argument('--logs', type=Path)
    args, remaining = parser.parse_known_args()
    RECORDED = args.recorded_gpt
    LOG_DIR = args.logs
    if LOG_DIR:
        LOG_DIR.mkdir(parents=True, exist_ok=True)
    (REPO / 'out').mkdir(exist_ok=True)
    unittest.main(argv=[sys.argv[0], *remaining])
