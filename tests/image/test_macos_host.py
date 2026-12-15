# SPDX-License-Identifier: BSD-2-Clause-Patent
"""Tests for macOS host build support (native APFS, ld-classic bridge, LZFSE, deb extraction)."""
import ctypes
import io
import json
import lzma
from pathlib import Path
import errno
import os
import plistlib
import runpy
import shutil
from unittest import mock
import struct
import subprocess
import sys
import tarfile
import tempfile
import unittest

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO / 'image'))
sys.path.insert(0, str(REPO / 'tools'))
sys.path.insert(0, str(REPO / 'tools/build-support'))


def _make_ar(members):
    buf = bytearray(b'!<arch>\n')
    for name, data in members:
        header = (f'{name:<16}{0:<12}{0:<6}{0:<6}{100644:<8}{len(data):<10}`\n').encode('ascii')
        assert len(header) == 60
        buf += header + data
        if len(data) & 1:
            buf += b'\n'
    return bytes(buf)


class DebExtractTest(unittest.TestCase):
    def test_dpkg_extracts_directly_when_available(self):
        import deb_extract
        with tempfile.TemporaryDirectory() as tmp, \
             mock.patch.object(shutil, 'which', return_value='/usr/bin/dpkg-deb'), \
             mock.patch.object(subprocess, 'run') as run:
            root = Path(tmp)
            deb_extract.extract(root / 'fixture.deb', root)
            run.assert_called_once_with(['/usr/bin/dpkg-deb', '-x', root / 'fixture.deb', root], check=True)

    def test_extracts_ar_deb_without_dpkg_deb(self):
        import deb_extract
        with tempfile.TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            tar_buf = io.BytesIO()
            with tarfile.open(fileobj=tar_buf, mode='w') as tar:
                payload = b'erhai-deb-test\n'
                info = tarfile.TarInfo('usr/share/erhai/test.txt')
                info.size = len(payload)
                info.mode = 0o644
                tar.addfile(info, io.BytesIO(payload))
            data_xz = lzma.compress(tar_buf.getvalue())
            deb = tmp / 'sample.deb'
            deb.write_bytes(_make_ar([
                ('debian-binary', b'2.0\n'),
                ('control.tar.xz', lzma.compress(b'')),
                ('data.tar.xz', data_xz),
            ]))
            dest = tmp / 'out'
            with mock.patch.object(deb_extract.shutil, 'which', return_value=None):
                deb_extract.extract(deb, dest)
            self.assertEqual((dest / 'usr/share/erhai/test.txt').read_bytes(), b'erhai-deb-test\n')


class TrustGateVirtioFSTest(unittest.TestCase):
    def test_root_matches_across_darwin_virtiofs_mount(self):
        import trust_gate
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / 'root.img'
            root.write_bytes(b'SHNGROOT' + b'\x01' * 4089)
            st = trust_gate.root_stat(root)
            digest = trust_gate.file_sha256(root)
            inv = {'root_stat': st, 'root_platform': 'darwin', 'root_sha256': digest}
            self.assertTrue(trust_gate.root_matches(inv, root))
            with mock.patch.object(trust_gate.sys, 'platform', 'linux'):
                self.assertFalse(trust_gate.root_matches({**inv, 'root_sha256': '0' * 64}, root))
            # Simulated VirtioFS mount in a Linux container changes st_dev/st_ino only.
            virtio_stat = [999, 13731, st[2], st[3]]
            with mock.patch.object(trust_gate, 'root_stat', return_value=virtio_stat), \
                 mock.patch.object(trust_gate.sys, 'platform', 'linux'):
                self.assertTrue(trust_gate.root_matches(inv, root))
                # Any size, mtime, header or platform mismatch must still be rejected.
                self.assertFalse(trust_gate.root_matches({**inv, 'root_platform': 'linux'}, root))
                self.assertFalse(trust_gate.root_matches({**inv, 'root_sha256': '0' * 64}, root))
                self.assertFalse(trust_gate.root_matches({**inv, 'root_sha256': ''}, root))
                self.assertFalse(trust_gate.root_matches({**inv, 'root_stat': [st[0], st[1], st[2] + 1, st[3]]}, root))
                self.assertFalse(trust_gate.root_matches({**inv, 'root_stat': [st[0], st[1], st[2], st[3] + 1]}, root))
                with root.open('r+b') as changed:
                    changed.seek(4096)
                    changed.write(b'X')
                self.assertFalse(trust_gate.root_matches(inv, root))
            # On darwin itself, synthetic dev/ino differences must never be accepted.
            with mock.patch.object(trust_gate, 'root_stat', return_value=virtio_stat), \
                 mock.patch.object(trust_gate.sys, 'platform', 'darwin'):
                self.assertFalse(trust_gate.root_matches(inv, root))


@unittest.skipUnless(sys.platform == 'darwin', 'macOS host tests')
class MacOSHostSupportTest(unittest.TestCase):
    def test_lzfse_uses_native_libcompression(self):
        import types
        injected = {}
        try:
            import apple_aea
        except ModuleNotFoundError as exc:
            if exc.name != 'cryptography':
                raise
            # Stub cryptography submodules so _Lzfse can be tested before cryptography is installed.
            for mod in (
                'cryptography',
                'cryptography.hazmat',
                'cryptography.hazmat.primitives',
                'cryptography.hazmat.primitives.serialization',
                'cryptography.hazmat.primitives.asymmetric',
                'cryptography.hazmat.primitives.asymmetric.ec',
                'cryptography.hazmat.primitives.ciphers',
                'cryptography.hazmat.primitives.ciphers.aead',
            ):
                injected[mod] = sys.modules.get(mod)
                m = types.ModuleType(mod)
                if mod.endswith('.primitives'):
                    m.serialization = object()
                elif mod.endswith('.asymmetric'):
                    m.ec = object()
                elif mod.endswith('.ciphers'):
                    m.Cipher = m.algorithms = m.modes = object()
                elif mod.endswith('.aead'):
                    m.AESGCM = object()
                sys.modules[mod] = m
            import apple_aea
        try:
            lib = ctypes.CDLL('/usr/lib/libcompression.dylib')
            enc = lib.compression_encode_buffer
            enc.restype = ctypes.c_size_t
            enc.argtypes = [ctypes.c_void_p, ctypes.c_size_t, ctypes.c_char_p,
                            ctypes.c_size_t, ctypes.c_void_p, ctypes.c_int]
            sample = b'OnePlus Pad 2 Pro native macOS build! ' * 512
            out = ctypes.create_string_buffer(len(sample) + 4096)
            packed_len = enc(out, len(out), sample, len(sample), None, 0x801)
            self.assertGreater(packed_len, 0)
            decoder = apple_aea._Lzfse()
            self.assertEqual(decoder(out.raw[:packed_len], len(sample)), sample)
        finally:
            if injected:
                sys.modules.pop('apple_aea', None)
                for mod, old in injected.items():
                    if old is None:
                        sys.modules.pop(mod, None)
                    else:
                        sys.modules[mod] = old

    def test_link_with_quoted_relative_response_file(self):
        import darling_macos as native
        ld = Path(subprocess.check_output(['/usr/bin/xcrun', '--find', 'ld-classic'], text=True).strip()).resolve()
        with tempfile.TemporaryDirectory(prefix='build space ') as tmp:
            output = Path(tmp).resolve()
            work = output / 'compile'
            work.mkdir()
            obj = work / 'hello world.o'
            subprocess.run(['cc', '-arch', 'arm64', '-x', 'c', '-c', '-o', obj, '-'],
                           input=b'int main(void) { return 0; }', check=True)
            sdk = Path(subprocess.check_output(['xcrun', '--show-sdk-path'], text=True).strip())
            lib = work / 'sdk/usr/lib'
            lib.mkdir(parents=True)
            shutil.copyfile(sdk / 'usr/lib/libSystem.tbd', lib / 'libSystem.tbd')
            shutil.copytree(sdk / 'usr/lib/system', lib / 'system', symlinks=True)
            (work / 'objects.rsp').write_text('"hello world.o"')
            roots = {'/build': output, '/project': REPO}
            cwd = '/build/compile'
            (work / 'escaped.rsp').write_text(r'hello\ world.o')
            self.assertEqual(list(native.expand_responses(['@escaped.rsp'], cwd, roots)), ['hello world.o'])
            args = ['-arch', 'arm64', '-platform_version', 'macos', '14.0', '14.0',
                    '-syslibroot', 'sdk', '-o', 'hello', '@objects.rsp', '-lSystem']
            status, report = native.link(ld, output, REPO, cwd, native.expand_responses(args, cwd, roots))
            self.assertEqual(status, 0, report)
            self.assertEqual((work / 'hello').read_bytes()[:4], bytes.fromhex('cffaedfe'))

            # A validated sysroot path still contains linker-discovered files. A symlink
            # to a library outside the build roots must remain unreadable at open time.
            with tempfile.TemporaryDirectory() as outside:
                library = Path(outside) / 'libSystem.tbd'
                (lib / 'libSystem.tbd').replace(library)
                (lib / 'libSystem.tbd').symlink_to(library)
                status, report = native.link(ld, output, REPO, cwd, native.expand_responses(args, cwd, roots))
                self.assertNotEqual(status, 0, report)

    def test_apfs_format_check_and_scan(self):
        import apfs_macos
        import trust_gate
        target_uuid = '8846FE78-2910-4297-AF97-D59BB6F8FC16'
        with tempfile.TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            vol = tmp / 'project.img'
            with vol.open('wb') as f:
                f.truncate(64 << 20)
            apfs_macos.format_volume(vol, 'Project', target_uuid)
            apfs_macos.check_volume(vol)
            # Exercise the same fixed scanner and mount path under the test user's privileges.
            with mock.patch.object(apfs_macos, '_helper_command', side_effect=lambda cmd, *args:
                                   [sys.executable, '-I', apfs_macos.__file__, cmd, *map(str, args)]):
                inv_out = tmp / 'Project.inventory'
                apfs_macos.scan_images([(vol, 'Project')], [inv_out], tmp / 'scan.log')
            records = trust_gate.inventory_records(inv_out)
            self.assertEqual(records, [])


class BuildBoundariesTest(unittest.TestCase):
    def test_seed_joins_the_data_template_accounts_and_refuses_a_taken_one(self):
        import seed_settings as seed
        originals = {seed.STAFF: plistlib.dumps(dict(name=['staff'], gid=['20'])),
                     seed.ADMIN: plistlib.dumps(dict(name=['admin'], gid=['80'], users=['root']))}
        seeded = {path: data for path, data, _, _, _ in seed.files({'user': 'alice', 'password': 'pw'}, originals)}
        self.assertEqual(plistlib.loads(seeded[seed.USERS + '/alice.plist'])['uid'], ['501'])
        self.assertEqual(plistlib.loads(seeded[seed.ADMIN])['users'], ['root', 'alice'])
        self.assertEqual(plistlib.loads(seeded[seed.STAFF])['gid'], ['20'])
        for name, uid in [('alice', '502'), ('someone', '501')]:
            originals[seed.USERS + '/existing.plist'] = plistlib.dumps(dict(name=[name], uid=[uid]))
            with self.assertRaisesRegex(ValueError, 'user name or UID already present'):
                list(seed.files({'user': 'alice', 'password': 'pw'}, originals))

    def test_macos_host_only_builds_project_and_requires_a_window_for_system_scans(self):
        import apfs_macos
        import build_volumes

        def helper(*args):
            return subprocess.run([sys.executable, '-I', apfs_macos.__file__, *args], capture_output=True, text=True)
        # The helper stages, checks and scans the project image ...
        self.assertIn('the following arguments are required: disk, overlay_tar', helper('project').stderr)
        self.assertIn('the following arguments are required: disk, overlay_tar, mounts_file', helper('verify-project').stderr)
        self.assertIn('the following arguments are required: image, label', helper('scan').stderr)
        # A standalone scan cannot select system volumes. Section scans cannot write them.
        for label in ('OS', 'Preboot', 'Data'):
            self.assertIn('required: offset, size, expected', helper('scan-system', 'disk.img', label).stderr)
        self.assertIn("invalid choice: 'Project'", helper('scan-system', 'disk.img', 'Project').stderr)
        for command in ('system', 'data', 'cryptex', 'verify-system', 'verify-data', 'prefs'):
            with self.subTest(command=command):
                result = helper(command)
                self.assertEqual(result.returncode, 2)
                self.assertIn(f"invalid choice: '{command}'", result.stderr)
        for label in ('OS', 'SystemOS', 'Data'):
            with self.subTest(label=label):
                self.assertIn(f"invalid choice: '{label}'", helper('scan', 'root.img', label).stderr)
        self.assertEqual(sorted(apfs_macos.LAYOUT), ['apfs', 'archive'])
        with tempfile.TemporaryDirectory() as folder:
            work = Path(folder)
            with mock.patch.object(sys, 'platform', 'darwin'), \
                 mock.patch.object(sys, 'argv', ['build_volumes.py', 'Disk', str(work / 'cache'), str(work)]), \
                 self.assertRaisesRegex(SystemExit, 'macOS hosts do not support the single-container system disk yet'):
                build_volumes.main()
            self.assertEqual(list(work.iterdir()), [])

    def test_pack_boot_gates_before_replacing_esp_pair(self):
        import trust_gate
        build = runpy.run_path(str(REPO / 'tools/build'))
        pack = build['pack_boot']
        with tempfile.TemporaryDirectory() as folder:
            out = Path(folder)
            root = out / 'root.img'
            root.write_bytes(b'root')
            data = out / 'seed'
            data.write_bytes(b'seed')
            trust = out / 'trustcache'
            trust.write_bytes(struct.pack('<III16sI', 1, 8, 2, bytes(16), 0))
            inventories = out / 'desktop/volumes'
            inventories.mkdir(parents=True)
            inv = dict(root_stat=trust_gate.root_stat(root), root_platform='darwin',
                       root_sha256=trust_gate.file_sha256(root), seed_sha256=trust_gate.file_sha256(data),
                       records=[])
            (inventories / 'inventory.json').write_text(json.dumps(inv))
            dtc = out / 'boot-inputs/tools'
            (dtc / 'usr/bin').mkdir(parents=True)
            (dtc / 'usr/bin/dtc').touch()
            (dtc / '.dtc-inputs.sha256').write_text(build['PIN']['dtc']['sha256'] + build['PIN']['libfdt']['sha256'])
            boot = out / 'boot-esp-persistent.img'
            payload = out / 'BOOT.BIN'
            boot.write_bytes(b'previous boot')
            payload.write_bytes(b'previous payload')
            fields = [b'kc', b'adt', data.read_bytes(), trust.read_bytes()]
            candidate = struct.pack('<4I1024s', *map(len, fields), b'') + b''.join(fields)

            def finish_container(*command):
                mounts = {}
                for i, arg in enumerate(command):
                    if arg == '-v':
                        host, container, *_ = command[i + 1].split(':')
                        mounts[container] = Path(host)
                for option, contents in [('--output', b'new boot'), ('--esp-bundle', candidate)]:
                    path = Path(command[command.index(option) + 1])
                    (mounts[str(path.parent)] / path.name).write_bytes(contents)
                if fail_gate:
                    os.utime(root, ns=(root.stat().st_atime_ns, inv['root_stat'][3] + 1000000000))

            with mock.patch.dict(pack.__globals__,
                                 linux_release=lambda *_: {'dtb': b'dtb'}, build_jobs=lambda: '1',
                                 wifi_country=lambda *_: '00', run=finish_container), \
                 mock.patch.dict(os.environ, PROJECT_REVISION='test'), mock.patch.object(sys, 'platform', 'darwin'):
                fail_gate = True
                with self.assertRaisesRegex(ValueError, 'Root image changed after signing inventory'):
                    pack(out, out, data, trust, persistent=True, esp=True, memory_map=out / 'map', root_image=root)
                self.assertEqual(boot.read_bytes(), b'previous boot')
                self.assertEqual(payload.read_bytes(), b'previous payload')
                self.assertEqual(list(out.glob('.pack-boot-*')), [])
                fail_gate = False
                os.utime(root, ns=(root.stat().st_atime_ns, inv['root_stat'][3]))
                pack(out, out, data, trust, persistent=True, esp=True, memory_map=out / 'map', root_image=root)
                current = (out / boot.stem).resolve(strict=True)
                self.assertEqual((current / boot.name).read_bytes(), b'new boot')
                self.assertEqual((current / payload.name).read_bytes(), candidate)

    def test_interrupted_esp_publication_keeps_one_generation(self):
        publish = runpy.run_path(str(REPO / 'tools/build'))['publish_boot']
        with tempfile.TemporaryDirectory() as folder, mock.patch.object(sys, 'platform', 'darwin'):
            out = Path(folder)
            (out / 'boot-inputs').mkdir()
            filename = 'boot-esp-persistent.img'
            current = out / Path(filename).stem

            def publish_pair(contents):
                with tempfile.TemporaryDirectory(dir=out) as folder:
                    stage = Path(folder)
                    (stage / filename).write_bytes(contents)
                    (stage / 'BOOT.BIN').write_bytes(contents)
                    publish(stage, out, filename, esp=True)

            publish_pair(b'old')
            snapshot = current.resolve(strict=True)
            replace = Path.replace

            def interrupt(path, destination):
                if destination == current:
                    raise InterruptedError
                return replace(path, destination)

            with mock.patch.object(Path, 'replace', interrupt), self.assertRaises(InterruptedError):
                publish_pair(b'interrupted')
            self.assertEqual(current.resolve(strict=True), snapshot)
            publish_pair(b'new')
            self.assertEqual([(snapshot / name).read_bytes() for name in (filename, 'BOOT.BIN')], [b'old'] * 2)
            latest = current.resolve(strict=True)
            self.assertEqual([(latest / name).read_bytes() for name in (filename, 'BOOT.BIN')], [b'new'] * 2)

    def test_darwin_scan_rejects_root_changed_during_scan(self):
        import apfs_macos
        import trust_gate
        with tempfile.TemporaryDirectory() as folder:
            work = Path(folder)
            root, seed = work / 'root.img', work / 'seed.img'
            root.write_bytes(b'original')
            seed.write_bytes(b'seed')
            times = root.stat()

            def scan_mutating_root(_targets, outputs, _log):
                root.write_bytes(b'modified')
                os.utime(root, ns=(times.st_atime_ns, times.st_mtime_ns))
                for target in outputs:
                    target.write_bytes(b'MACHINV1' + bytes(20))

            with mock.patch.object(sys, 'platform', 'darwin'), \
                 mock.patch.object(apfs_macos, 'system_targets', return_value=[(root, 'OS', 0, 8, 'uuid')]), \
                 mock.patch.object(trust_gate, 'regions', return_value=(0, [])), \
                 mock.patch.object(apfs_macos, 'scan_images', side_effect=scan_mutating_root), \
                 self.assertRaisesRegex(ValueError, 'image changed while building its trust inventory'):
                trust_gate.scan(root, seed, work, None)
            self.assertFalse((work / 'inventory.json').exists())

    def _disk(self, work):
        import build_volumes
        import system_disk
        disk = work / 'disk.img'
        size = 64 << 30
        with disk.open('xb') as stream:
            stream.truncate(size)
        offset, length = system_disk.geometry(size)[1]
        ids = dict(build_volumes.UUID, System='00000000-0000-4000-8000-000000000001')
        roles = {'Data': 64, 'Preboot': 16, 'System': 1, 'VM': 8}
        volumes = [dict(role=role, uuid=ids[name]) for name, role in roles.items()]
        layout = dict(offset=offset, size=length, volumes=volumes)
        (work / 'disk.json').write_text(json.dumps(dict(main=layout)))
        return disk, layout

    def test_darwin_inventory_targets_and_readback(self):
        import trust_gate
        import apfs_macos as ap
        with tempfile.TemporaryDirectory() as folder, mock.patch.object(sys, 'platform', 'darwin'):
            work = Path(folder)
            disk, layout = self._disk(work)
            project = work / 'project.img'
            project.write_bytes(b'packed')
            seed = work / 'seed.img'
            seed.write_bytes(b'seed')

            def scan(targets, outputs, log):
                self.assertEqual([t[1] for t in targets], ['OS', 'Preboot', 'Data', 'Project'])
                self.assertEqual([t[-1] for t in targets[:3]], [layout['volumes'][i]['uuid'] for i in (2, 1, 0)])
                self.assertTrue(all(t[0] == disk for t in targets[:3]))
                self.assertNotEqual(targets[-1][0], disk)
                for target, out in zip(targets, outputs, strict=True):
                    path = f'/image/{target[1]}/shader'.encode()
                    out.write_bytes(b'MACHINV1' + struct.pack('<5I', len(path), 0x1000013, 0, 13, 0) + path + bytes(20))

            with mock.patch.object(ap, 'scan_images', side_effect=scan), \
                 mock.patch.object(trust_gate, 'regions', return_value=(0, [])), \
                 mock.patch.object(trust_gate, 'stable_digest', return_value=(trust_gate.input_stamp(disk.stat()), 'digest')):
                inventory = trust_gate.scan(disk, seed, work, None, project_image=project)
            self.assertEqual([r['path'].split('/')[2] for r in inventory['records']], ['OS', 'Preboot', 'Data', 'Project'])
            root = json.loads((work / 'root-inventory.json').read_text())
            self.assertEqual(root['records'], inventory['records'][:3])
            self.assertFalse(list(work.glob('.scan-*')))

    def test_darwin_refuses_invalid_window_or_roles(self):
        import apfs_macos as ap
        with tempfile.TemporaryDirectory() as folder:
            work = Path(folder)
            disk, layout = self._disk(work)
            for bad in (dict(offset=-512), dict(size=layout['size'] + 512),
                        dict(volumes=layout['volumes'][:-1]), dict(volumes=layout['volumes'] * 2)):
                (work / 'disk.json').write_text(json.dumps(dict(main=layout | bad)))
                with self.assertRaises(ValueError):
                    ap.system_targets(disk)

    def test_darwin_selects_attached_volume_and_detaches_on_error(self):
        import apfs_macos as ap
        with tempfile.TemporaryDirectory() as folder:
            disk, layout = self._disk(Path(folder))
            _, label, offset, size, expected = ap.system_targets(disk)[0]
            entries = [{'dev-entry': '/dev/disk6'},
                       {'dev-entry': '/dev/disk7s2', 'content-hint': ap.APFS_VOLUME_HINT},
                       {'dev-entry': '/dev/disk7s1', 'content-hint': ap.APFS_VOLUME_HINT},
                       {'dev-entry': '/dev/disk7', 'content-hint': ap.APFS_CONTAINER_HINT}]
            vol = dict(DeviceIdentifier='disk7s1', Roles=['System'], APFSVolumeUUID=expected)
            for bad in (None, dict(Roles=['Data']), dict(APFSVolumeUUID=layout['volumes'][0]['uuid']),
                        dict(DeviceIdentifier='disk9s1'), 'duplicate'):
                volumes = [vol, vol] if bad == 'duplicate' else [vol | (bad or {})]
                info = dict(ContainerReference='disk7', PhysicalStores=[dict(DeviceIdentifier='disk6')], Volumes=volumes)
                results = [plistlib.dumps({'system-entities': entries}), plistlib.dumps(dict(Containers=[info]))]
                with mock.patch.object(subprocess, 'check_output', side_effect=results) as attach, \
                     mock.patch.object(ap, '_run') as run:
                    with self.assertRaises(ValueError if bad else InterruptedError):
                        with ap.attach_raw(disk, selection=(label, offset, size, expected)) as (_, _, device):
                            self.assertEqual(device, '/dev/disk7s1')
                            raise InterruptedError
                    command = attach.call_args_list[0].args[0]
                    self.assertIn('-readonly', command)
                    self.assertEqual(command[command.index('-section') + 1], f'{offset // 512},{size // 512}')
                    run.assert_called_once_with(['hdiutil', 'detach', '/dev/disk6'])

    def test_darwin_corrupt_inventory_is_not_published(self):
        import apfs_macos as ap
        import trust_gate
        with tempfile.TemporaryDirectory() as folder, mock.patch.object(sys, 'platform', 'darwin'):
            work = Path(folder)
            disk, _ = self._disk(work)
            seed = work / 'seed.img'
            seed.write_bytes(b'seed')

            def corrupt(targets, outputs, log):
                for path in outputs:
                    path.write_bytes(b'MACHINV1' + bytes(20))
                outputs[-1].write_bytes(b'MACHINV1' + bytes(19))

            with mock.patch.object(ap, 'scan_images', side_effect=corrupt), \
                 mock.patch.object(trust_gate, 'stable_digest', return_value=(trust_gate.input_stamp(disk.stat()), 'digest')), \
                 self.assertRaisesRegex(ValueError, 'truncated inventory'):
                trust_gate.scan(disk, seed, work, None)
            for name in ('inventory.json', 'root-inventory.json'):
                self.assertFalse((work / name).exists())
            self.assertFalse(list(work.glob('.scan-*')))

    def test_darwin_supplied_root_still_requires_binding(self):
        import apfs_macos as ap
        import trust_gate
        with tempfile.TemporaryDirectory() as folder, mock.patch.object(sys, 'platform', 'darwin'):
            work = Path(folder)
            disk, seed, cached = work / 'disk.img', work / 'seed.img', work / 'cached.json'
            disk.write_bytes(b'original')
            seed.write_bytes(b'seed')
            cached.write_text(json.dumps(dict(**trust_gate.root_binding(disk), records=[])))
            with mock.patch.object(ap, 'scan_images') as scan:
                trust_gate.scan(disk, seed, work, None, root_inventory=cached)
                self.assertEqual(scan.call_args.args[0], [])
                disk.write_bytes(b'modified')
                with self.assertRaisesRegex(ValueError, 'Root image changed'):
                    trust_gate.scan(disk, seed, work, None, root_inventory=cached)
                scan.assert_called_once()

    def test_failed_boot_rename_restores_published_payload(self):
        publish = runpy.run_path(str(REPO / 'tools/build'))['publish_boot']
        with tempfile.TemporaryDirectory() as folder, mock.patch.object(sys, 'platform', 'linux'):
            out = Path(folder)
            (out / 'boot-inputs').mkdir()
            stage = out / 'stage'
            stage.mkdir()
            payload = out / 'BOOT.BIN'
            payload.write_bytes(b'previous payload')
            boot = out / 'boot.img'
            boot.write_bytes(b'previous boot')
            (stage / 'BOOT.BIN').write_bytes(b'candidate payload')
            with self.assertRaises(FileNotFoundError):
                publish(stage, out, boot.name, esp=True)
            self.assertEqual(payload.read_bytes(), b'previous payload')
            self.assertEqual(boot.read_bytes(), b'previous boot')

    def test_native_scanner_command(self):
        import apfs_macos
        import trust_gate
        with mock.patch.object(sys, 'platform', 'darwin'), self.assertRaisesRegex(ValueError, '--scanner'):
            trust_gate.scan(None, None, None, '/build/scanner')
        from contextlib import nullcontext
        with mock.patch.object(apfs_macos, '_run') as run, \
             mock.patch.object(apfs_macos, 'mount_apfs_image', return_value=nullcontext()):
            apfs_macos._scan_volume(Path('root.img'), 'Project')
        compiler, scan = run.call_args_list
        self.assertEqual(compiler.args[0][0:3], ['/usr/bin/cc', '-O2', REPO / 'image/macho_inventory.c'])
        self.assertEqual(scan.args[0][0], compiler.args[0][-1])

    def test_restrict_link_paths_and_response_arguments(self):
        import darling_macos as native
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / 'out'
            out.mkdir()
            (out / 'source').symlink_to(REPO)
            roots = {'/build': out, '/project': REPO}
            for args in (['-o', '/project/new'], ['-o', 'source/new'], ['-o', '../new'],
                         ['/etc/passwd'], ['-lto_library', '/build/library'], ['-map', '/tmp/map'], ['-o', '/tmp/result']):
                with self.subTest(args=args), self.assertRaises(ValueError):
                    native.link_args(args, '/build', roots)
            (out / 'objects.rsp').write_text('-o /project/new')
            with self.assertRaises(ValueError):
                native.link_args(native.expand_responses(['@objects.rsp'], '/build', roots), '/build', roots)
            with self.assertRaises(ValueError):
                list(native.expand_responses(['@../elsewhere.rsp'], '/build', roots))

    def test_cleanup_failure_still_unmounts_and_detaches(self):
        import apfs_macos as apfs
        info = plistlib.dumps({'system-entities': [{'dev-entry': '/dev/diskA'},
            {'dev-entry': '/dev/diskB', 'content-hint': apfs.APFS_VOLUME_HINT}]})
        def run(command):
            if 'detach' in command:
                raise OSError('detach failed')
        with tempfile.TemporaryDirectory() as tmp, \
             mock.patch.object(subprocess, 'check_output', return_value=info), \
             mock.patch.object(apfs, '_run', side_effect=run) as calls, \
             mock.patch.object(apfs, '_cleanup_daemon_clutter', side_effect=OSError('dotfile')):
            with self.assertRaisesRegex(OSError, 'dotfile') as exc:
                with apfs.mount_apfs_image('fixture', Path(tmp) / 'm', readonly=False):
                    pass
            self.assertEqual([c.args[0][0] for c in calls.call_args_list], ['mount_apfs', 'umount', 'hdiutil'])
            self.assertIn('detach failed', str(exc.exception.__notes__))

    def test_seek_data_propagates_io_error(self):
        import apfs_macos
        with tempfile.NamedTemporaryFile() as disk:
            disk.truncate(4096)
            with mock.patch.object(os, 'lseek', side_effect=OSError(errno.EIO, 'read error')):
                with self.assertRaises(OSError) as error:
                    apfs_macos._patch_volume_uuid(disk.name, '8846FE78-2910-4297-AF97-D59BB6F8FC16')
                self.assertEqual(error.exception.errno, errno.EIO)


if __name__ == '__main__':
    unittest.main()
