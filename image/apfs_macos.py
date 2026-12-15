# SPDX-License-Identifier: BSD-2-Clause-Patent
"""Native macOS APFS volume assembly and Mach-O inventory without QEMU/KVM.

Uses macOS's own raw disk image attachment (hdiutil), APFS formatter (newfs_apfs),
native kernel APFS mount (mount_apfs) and checker (fsck_apfs). A Mac host can scan
a completed system disk; assembly of that disk still requires Linux.
Writing the project image's root-owned tree and scanning a mounted volume escalate
only this helper via sudo, so ownership and permissions are preserved.
"""
import argparse
from contextlib import contextmanager
import errno
import os
from pathlib import Path
import plistlib
import shutil
import stat
import struct
import subprocess
import sys
import tarfile
import tempfile
import tomllib
import uuid

HERE = Path(__file__).resolve().parent
APFS_CONTAINER_HINT = 'EF57347C-0000-11AA-AA11-00306543ECAC'
APFS_VOLUME_HINT = '41504653-0000-11AA-AA11-00306543ECAC'
LAYOUT = tomllib.loads((HERE / 'system-macos.toml').read_text())
APFS = LAYOUT['apfs']
ARCHIVE = LAYOUT['archive']


def _run(command, **options):
    options.setdefault('stdout', sys.stderr)
    return subprocess.run([str(c) for c in command], check=True, **options)


def fletcher64(block):
    """Compute the 8-byte little-endian APFS Fletcher-64 checksum of a 4 KiB block."""
    s1 = 0
    s2 = 0
    for (val,) in struct.iter_unpack('<I', block[8:]):
        s1 = (s1 + val) % 0xffffffff
        s2 = (s2 + s1) % 0xffffffff
    c1 = 0xffffffff - ((s1 + s2) % 0xffffffff)
    c2 = 0xffffffff - ((s1 + c1) % 0xffffffff)
    return struct.pack('<II', c1, c2)


def _patch_volume_uuid(disk, target_uuid):
    """Set apfs_vol_uuid (offset 0xF0) on valid APSB blocks using SEEK_DATA so sparse disks stay sparse."""
    raw_uuid = uuid.UUID(str(target_uuid)).bytes
    logical = Path(disk).stat().st_size
    patched = 0
    fd = os.open(disk, os.O_RDWR)
    try:
        pos = 0
        while pos < logical:
            try:
                start = os.lseek(fd, pos, os.SEEK_DATA)
            except OSError as exc:
                if exc.errno == errno.ENXIO:
                    break
                raise
            end = min(os.lseek(fd, start, os.SEEK_HOLE), logical)
            block_off = (start // 4096) * 4096
            while block_off < end:
                raw = os.pread(fd, 4096, block_off)
                if len(raw) == 4096 and raw[32:36] == b'APSB' and fletcher64(raw) == raw[:8]:
                    blk = bytearray(raw)
                    blk[0xF0:0x100] = raw_uuid
                    blk[:8] = fletcher64(blk)
                    if os.pwrite(fd, bytes(blk), block_off) != 4096:
                        raise RuntimeError(f'{disk}: short pwrite at {block_off:#x}')
                    patched += 1
                block_off += 4096
            pos = end
        os.fsync(fd)
    finally:
        os.close(fd)
    if patched < 1:
        raise RuntimeError(f'{disk}: no APFS volume superblock (APSB) found to stamp UUID')


@contextmanager
def _cleanup(action, *args):
    """Run cleanup even after failure, retaining the first exception and any cleanup diagnostics."""
    original = None
    try:
        yield
    except BaseException as exc:
        original = exc
        raise
    finally:
        try:
            action(*args)
        except Exception as exc:
            if original is None:
                raise
            original.add_note(f'cleanup failed: {exc}')


@contextmanager
def _mount_workspace(prefix):
    # A failed unmount may leave a live filesystem here. Never recursively remove it.
    # Under sudo the caller may own TMPDIR. Its parent must not permit replacing the private workspace.
    parent = '/private/tmp' if sys.platform == 'darwin' and os.geteuid() == 0 else None
    directory = Path(tempfile.mkdtemp(prefix=prefix, dir=parent))
    with _cleanup(directory.rmdir):
        yield directory


def system_targets(image):
    """Resolve the three inventory labels against the main container, never the first volume."""
    import json
    import build_volumes
    import system_disk

    disk = Path(image)
    info = disk.lstat()
    if not stat.S_ISREG(info.st_mode):
        raise ValueError('expected a regular system image')
    offset, size = system_disk.geometry(info.st_size)[1]
    layout = json.loads(disk.with_name('disk.json').read_text())['main']
    if (layout['offset'], layout['size']) != (offset, size):
        raise ValueError('wrong main container window')
    roles = {v['role']: str(uuid.UUID(v['uuid'])).upper() for v in layout['volumes']}
    # apfs-add-volumes.py: ROLES for System, Preboot, Data and VM.
    labels = {'OS': 0x1, 'Preboot': 0x10, 'Data': 0x40, 'VM': 0x8}
    if (set(roles) != set(labels.values()) or len(layout['volumes']) != len(roles)
            or len(set(roles.values())) != len(roles)):
        raise ValueError('missing or duplicate APFS role or UUID')
    for name in ('Data', 'Preboot', 'VM'):
        if roles[labels[name]] != build_volumes.UUID[name].upper():
            raise ValueError(f'wrong {name} UUID')
    return [(disk, name, offset, size, roles[labels[name]]) for name in ('OS', 'Preboot', 'Data')]


def _selected_device(entities, raw, container, label, expected):
    listing = plistlib.loads(subprocess.check_output(['diskutil', 'apfs', 'list', '-plist', container]))
    info, = listing['Containers']
    store, = info['PhysicalStores']
    if '/dev/' + info['ContainerReference'] != container or '/dev/' + store['DeviceIdentifier'] != raw:
        raise ValueError('APFS container does not belong to this attachment')
    role = 'System' if label == 'OS' else label
    volume, = [v for v in info['Volumes'] if v['Roles'] == [role]]
    device = '/dev/' + volume['DeviceIdentifier']
    attached = {e['dev-entry'] for e in entities if e.get('content-hint') == APFS_VOLUME_HINT}
    if device not in attached or volume['APFSVolumeUUID'].upper() != expected:
        raise ValueError(f'wrong device or UUID for {role}')
    return device


@contextmanager
def attach_raw(image, *, readonly=True, selection=None):
    """Attach a raw APFS image without auto-mounting; yield (raw_dev, container_dev, vol_dev)."""
    cmd = ['hdiutil', 'attach', '-plist', '-imagekey', 'diskimage-class=CRawDiskImage',
           '-nomount', '-noverify']
    if readonly:
        cmd.append('-readonly')
    if selection:
        label, offset, length, expected = selection
        info = Path(image).lstat()
        sector = 512  # hdiutil attach -section uses 512-byte sectors
        if (not readonly or not stat.S_ISREG(info.st_mode) or offset <= 0 or length <= 0
                or offset % sector or length % sector or offset + length > info.st_size):
            raise ValueError('expected a read-only section of a regular image')
        cmd.extend(['-section', f'{offset // sector},{length // sector}'])
    cmd.append(str(Path(image).absolute()))
    info = plistlib.loads(subprocess.check_output(cmd))
    entities = info.get('system-entities', [])
    raw_dev = next((e['dev-entry'] for e in entities if not e.get('content-hint')), None)
    if raw_dev is None and entities:
        raw_dev = entities[0]['dev-entry']
    if not raw_dev:
        raise RuntimeError(f'{image}: hdiutil returned no device')
    with _cleanup(_run, ['hdiutil', 'detach', raw_dev]):
        cont_dev = next((e['dev-entry'] for e in entities if e.get('content-hint') == APFS_CONTAINER_HINT), None)
        vol_dev = next((e['dev-entry'] for e in entities if e.get('content-hint') == APFS_VOLUME_HINT), None)
        if selection:
            cont_dev, = [e['dev-entry'] for e in entities if e.get('content-hint') == APFS_CONTAINER_HINT]
            vol_dev = _selected_device(entities, raw_dev, cont_dev, label, expected)
        yield raw_dev, cont_dev, vol_dev


@contextmanager
def mount_apfs_image(image, mountpoint, *, readonly=True, selection=None):
    """Attach and mount a raw APFS image at mountpoint, detaching cleanly on exit."""
    mountpoint = Path(mountpoint)
    mountpoint.mkdir()

    def remove_mountpoint():
        if mountpoint.is_mount():
            raise RuntimeError(f'{mountpoint}: volume is still mounted')
        mountpoint.rmdir()

    with _cleanup(remove_mountpoint), attach_raw(image, readonly=readonly, selection=selection) as (_, _, vol_dev):
        if not vol_dev:
            raise RuntimeError(f'{image}: no APFS volume synthesized by hdiutil')
        opts = APFS['read_mount'] if readonly else APFS['write_mount']
        _run(['mount_apfs', '-o', opts, vol_dev, str(mountpoint)])
        with _cleanup(_run, ['umount', str(mountpoint)]):
            if readonly:
                yield mountpoint
            else:
                with _cleanup(_cleanup_daemon_clutter, mountpoint):
                    yield mountpoint


def _cleanup_daemon_clutter(mountpoint):
    for name in APFS['cleanup']:
        clutter = Path(mountpoint) / name
        if clutter.is_symlink() or clutter.is_file():
            clutter.unlink(missing_ok=True)
        elif clutter.is_dir():
            shutil.rmtree(clutter)


def format_volume(disk, label, vol_uuid):
    """Create a raw partitionless APFS container on disk with exact label and volume UUID."""
    with attach_raw(disk, readonly=False) as (raw_dev, _, _):
        _run(['newfs_apfs', '-v', label, *APFS['format_ownership'], raw_dev])
    _patch_volume_uuid(disk, vol_uuid)
    with attach_raw(disk, readonly=True) as (_, cont_dev, _):
        if not cont_dev:
            raise RuntimeError(f'{disk}: formatted image did not attach as an APFS container')
        apfs = plistlib.loads(subprocess.check_output(['diskutil', 'apfs', 'list', '-plist', cont_dev]))
        actual = apfs['Containers'][0]['Volumes'][0]['APFSVolumeUUID']
        if actual.upper() != str(vol_uuid).upper():
            raise RuntimeError(f'{disk}: expected volume UUID {vol_uuid}, got {actual}')


def check_volume(disk):
    """Run Apple's native fsck_apfs read-only check on a raw APFS container."""
    with attach_raw(disk, readonly=True) as (_, cont_dev, _):
        if not cont_dev:
            raise RuntimeError(f'{disk}: missing APFS container for fsck_apfs')
        _run(['fsck_apfs', '-n', '-l', cont_dev])


def _extract_overlay(overlay_tar, dst_root):
    # build_volumes.overlay emits recipe modes and owners, with no source inode flags.
    _run(['tar', '-C', dst_root, *ARCHIVE['metadata'], '-xf', overlay_tar])


def _verify_overlay(overlay_tar, mounted_root):
    """Verify every member of overlay.tar is present on the mounted volume with matching content/link/mode."""
    mounted_root = Path(mounted_root)
    with tarfile.open(overlay_tar) as tar:
        for member in tar.getmembers():
            rel = member.name.removeprefix('./').lstrip('/')
            if not rel:
                continue
            target = mounted_root / rel
            st = target.lstat()
            if member.issym():
                if not stat.S_ISLNK(st.st_mode):
                    raise RuntimeError(f'verify: expected symlink at {rel}')
                if os.readlink(target) != member.linkname:
                    raise RuntimeError(f'verify: symlink target mismatch at {rel}')
            elif member.isfile():
                if not stat.S_ISREG(st.st_mode):
                    raise RuntimeError(f'verify: expected regular file at {rel}')
                expected = tar.extractfile(member).read()
                if target.read_bytes() != expected:
                    raise RuntimeError(f'verify: content mismatch at {rel}')
                if stat.S_IMODE(st.st_mode) != (member.mode & 0o7777):
                    raise RuntimeError(f'verify: mode mismatch at {rel}')
                if st.st_uid != member.uid or st.st_gid != member.gid:
                    raise RuntimeError(f'verify: owner mismatch at {rel}: {st.st_uid}:{st.st_gid} != {member.uid}:{member.gid}')


def _stage_project_root(disk, overlay_tar):
    with _mount_workspace(prefix='erhai-proj-') as tmp:
        with mount_apfs_image(disk, Path(tmp) / 'm', readonly=False) as mnt:
            _extract_overlay(overlay_tar, mnt)


def _helper_command(subcommand, *args):
    cmd = [sys.executable, '-I', str(Path(__file__).resolve()), subcommand, *(str(a) for a in args)]
    return ['sudo', *cmd] if os.geteuid() != 0 else cmd


def _run_privileged(subcommand, *args, log_path=None):
    cmd = _helper_command(subcommand, *args)
    if log_path is not None:
        with Path(log_path).open('wb') as log:
            proc = subprocess.run(cmd, stdout=log, stderr=subprocess.STDOUT)
        if proc.returncode:
            tail = '\n'.join(Path(log_path).read_text(errors='replace').splitlines()[-30:])
            raise RuntimeError(f'apfs_macos {subcommand} failed ({proc.returncode}); see {log_path}\n{tail}')
    else:
        _run(cmd)


def _verify_project_root(disk, overlay_tar, mounts_file):
    with _mount_workspace(prefix='erhai-proj-verify-') as tmp:
        with mount_apfs_image(disk, Path(tmp) / 'm', readonly=True) as mnt:
            _verify_overlay(overlay_tar, mnt)
            if not (mnt / mounts_file).is_file():
                raise RuntimeError(f'verify: missing {mounts_file}')


def stage_project(disk, overlay_tar, mounts_file, log_path):
    _run_privileged('project', disk, overlay_tar, log_path=log_path)
    check_volume(disk)
    _run_privileged('verify-project', disk, overlay_tar, mounts_file,
                    log_path=Path(log_path).with_name('Project-verify.log'))


def _rewrite_inventory_prefix(raw_path, dest_path, strip_prefix):
    """Rewrite MACHINV1 record paths by stripping strip_prefix so paths match /image/<label>/..."""
    prefix_bytes = strip_prefix.encode('utf-8', 'surrogateescape')
    with Path(raw_path).open('rb') as src, Path(dest_path).open('wb') as dst:
        magic = src.read(8)
        if magic != b'MACHINV1':
            raise ValueError(f'{raw_path}: incomplete Mach-O inventory')
        dst.write(magic)
        while True:
            hdr = src.read(20)
            if len(hdr) != 20:
                raise ValueError(f'{raw_path}: truncated inventory')
            length, cpu, sub, kind, size = struct.unpack('<5I', hdr)
            if not length:
                dst.write(hdr)
                break
            name = src.read(length)
            blob = src.read(size)
            if len(name) != length or len(blob) != size:
                raise ValueError(f'{raw_path}: truncated inventory record')
            if name.startswith(prefix_bytes):
                name = name[len(prefix_bytes):]
            dst.write(struct.pack('<5I', len(name), cpu, sub, kind, size))
            dst.write(name)
            dst.write(blob)


def _scan_volume(image, label, window=None):
    # Only the repository scanner runs here. Its executable stays in the helper's
    # private directory; stdout and stderr were opened by the invoking user.
    with _mount_workspace(prefix='erhai-scan-') as work:
        scanner = work / 'macho-inventory'
        with _cleanup(scanner.unlink, True):
            _run(['/usr/bin/cc', '-O2', HERE / 'macho_inventory.c', '-o', scanner],
                 cwd=work, env={'PATH': '/usr/bin:/bin', 'TMPDIR': str(work)})
            parent = work / 'image'
            parent.mkdir()
            selection = (label, *window) if window else None
            with _cleanup(parent.rmdir), mount_apfs_image(image, parent / label, selection=selection):
                _run([scanner, './image/' + label], cwd=work, stdout=sys.stdout)


def scan_images(targets, outputs, log_path):
    with Path(log_path).open('wb') as log, tempfile.TemporaryDirectory() as tmp:
        raw = Path(tmp) / 'inventory'
        for target, destination in zip(targets, outputs, strict=True):
            command = _helper_command('scan' if target[1] == 'Project' else 'scan-system', *target)
            with raw.open('wb') as out:
                _run(command, stdout=out, stderr=log)
            _rewrite_inventory_prefix(raw, destination, '.')


def main():
    if os.geteuid() == 0:
        os.environ['PATH'] = '/usr/bin:/bin:/usr/sbin:/sbin'
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='cmd', required=True)

    p_proj = sub.add_parser('project')
    p_proj.add_argument('disk', type=Path)
    p_proj.add_argument('overlay_tar', type=Path)

    p_vproj = sub.add_parser('verify-project')
    p_vproj.add_argument('disk', type=Path)
    p_vproj.add_argument('overlay_tar', type=Path)
    p_vproj.add_argument('mounts_file')

    p_scan = sub.add_parser('scan')
    p_scan.add_argument('image', type=Path)
    p_scan.add_argument('label', choices=('Project',))

    p_system = sub.add_parser('scan-system')
    p_system.add_argument('image', type=Path)
    p_system.add_argument('label', choices=('OS', 'Preboot', 'Data'))
    p_system.add_argument('offset', type=int)
    p_system.add_argument('size', type=int)
    p_system.add_argument('expected', type=uuid.UUID)

    args = parser.parse_args()
    if args.cmd == 'project':
        _stage_project_root(args.disk, args.overlay_tar)
    elif args.cmd == 'verify-project':
        _verify_project_root(args.disk, args.overlay_tar, args.mounts_file)
    elif args.cmd == 'scan':
        _scan_volume(args.image, args.label)
    elif args.cmd == 'scan-system':
        _scan_volume(args.image, args.label, (args.offset, args.size, str(args.expected).upper()))


if __name__ == '__main__':
    main()
