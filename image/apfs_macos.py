# SPDX-License-Identifier: BSD-2-Clause-Patent
"""Native macOS APFS volume assembly and Mach-O inventory without QEMU/KVM.

Uses macOS's own raw disk image attachment (hdiutil), APFS formatter (newfs_apfs),
native kernel APFS mount (mount_apfs) and checker (fsck_apfs). A Mac host builds
and scans only the project image; the system disk is built and scanned on Linux.
Writing the project image's root-owned tree and scanning a mounted volume escalate
only this helper via sudo, so ownership and permissions are preserved.
"""
import argparse
from contextlib import contextmanager
import errno
import hashlib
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


# image/patches/linux-apfs-rw-archive-flags.patch: policy bits, not storage representation.
_STOCK_FLAGS = 0x00188081
_STORAGE = {b'com.apple.decmpfs', b'com.apple.fs.symlink', b'com.apple.fs.firmlink', b'com.apple.ResourceFork'}
_INTEL = ('dyld_shared_cache_x86_64', 'aot_shared_cache')  # system-cryptex.sh


def _stock_xattrs(path, values=None):
    """Darwin sys/xattr.h: Python's os.*xattr functions are Linux-only."""
    import ctypes as c

    libc = c.CDLL(None, use_errno=True)
    nofollow = 1  # XATTR_NOFOLLOW
    target = os.fsencode(path)

    def call(fn, *args):
        result = fn(target, *args)
        if result < 0:
            err = c.get_errno()
            raise OSError(err, os.strerror(err), path)
        return result

    def read(fn, *args, position=()):
        fn.restype = c.c_ssize_t
        size = call(fn, *args, None, c.c_size_t(0), *position, nofollow)
        buf = c.create_string_buffer(size)
        count = call(fn, *args, buf, c.c_size_t(size), *position, nofollow)
        if count != size:
            raise RuntimeError(f'{path}: xattrs changed during copy')
        return buf.raw

    if values is not None:
        for name, value in values.items():
            call(libc.setxattr, name, value, c.c_size_t(len(value)), 0, nofollow)
        return
    return {name: read(libc.getxattr, name, position=(0,))
            for name in read(libc.listxattr).split(b'\0') if name and name not in _STORAGE}


def _stock_members(source, rel=Path('.'), *, os_cryptex):
    info = (source / rel).lstat()
    if stat.S_ISDIR(info.st_mode):
        for child in (source / rel).iterdir():
            if os_cryptex and rel == Path('System/Library/dyld') and child.name.startswith(_INTEL):
                continue
            yield from _stock_members(source, rel / child.name, os_cryptex=os_cryptex)
    elif not (stat.S_ISREG(info.st_mode) or stat.S_ISLNK(info.st_mode)):
        raise ValueError(f'unsupported stock member: {rel}')
    yield rel, info


def _stock_trees(template, app, system, data, preboot):
    yield template, data, False
    yield app, preboot / 'Cryptexes/App', False
    yield system, preboot / 'Cryptexes/OS', True


def stage_stock(template, app, system, data, preboot):
    """Populate private, empty scratch trees before account seeding. Discard both on error."""
    for root in (template, app, system, data, preboot):
        if not stat.S_ISDIR(root.lstat().st_mode):
            raise ValueError(f'expected a directory: {root}')
    for root in (data.resolve(), preboot.resolve()):
        for source in (template.resolve(), app.resolve(), system.resolve()):
            if root.is_relative_to(source) or source.is_relative_to(root):
                raise ValueError('overlapping source and destination')
    if data.samefile(preboot) or any(data.iterdir()) or any(preboot.iterdir()):
        raise ValueError('expected separate empty Data and Preboot trees')
    for source, dest, is_os in _stock_trees(template, app, system, data, preboot):
        if dest != data:
            dest.mkdir(parents=True)
        members = list(_stock_members(source, os_cryptex=is_os))
        options = ['-p', '--no-mac-metadata', '--no-xattrs', '--no-fflags']
        with tempfile.TemporaryFile() as names:
            for rel, _ in members:
                names.write(os.fsencode(rel) + b'\0')
            names.seek(0)
            cmd = ['tar', '-C', source, *options, '--no-recursion', '-cf', '-', '--null', '-T', '-']
            with subprocess.Popen(cmd, stdin=names, stdout=subprocess.PIPE) as archive:
                with archive.stdout:
                    _run(['tar', '-C', dest, *options, '-xf', '-'], stdin=archive.stdout)
                if archive.wait():
                    raise subprocess.CalledProcessError(archive.returncode, cmd)
        # Children precede parents so a restored policy flag cannot prevent child creation.
        for rel, info in members:
            target = dest / rel
            _stock_xattrs(target, _stock_xattrs(source / rel))
            flags = target.lstat().st_flags
            wanted = (flags & ~_STOCK_FLAGS) | (info.st_flags & _STOCK_FLAGS)
            if flags != wanted:
                os.chflags(target, wanted, follow_symlinks=False)


def verify_stock(template, app, system, data, preboot):
    """Compare the pre-overlay copy after read-only remount, without following image links."""
    if not all(stat.S_ISDIR(p.lstat().st_mode) for p in (template, app, system, data, preboot, preboot / 'Cryptexes')):
        raise RuntimeError('invalid Data or Preboot directory')
    for source, dest, is_os in _stock_trees(template, app, system, data, preboot):
        expected = dict(_stock_members(source, os_cryptex=is_os))
        actual = dict(_stock_members(dest, os_cryptex=False))
        if expected.keys() != actual.keys():
            raise RuntimeError(f'{dest}: stock member mismatch')
        for rel, info in expected.items():
            left, right = source / rel, dest / rel
            copied = actual[rel]
            if (info.st_mode != copied.st_mode or info.st_uid != copied.st_uid or info.st_gid != copied.st_gid
                    or (info.st_flags ^ copied.st_flags) & _STOCK_FLAGS or _stock_xattrs(left) != _stock_xattrs(right)):
                raise RuntimeError(f'{right}: stock metadata mismatch')
            if stat.S_ISLNK(info.st_mode) and os.readlink(left) != os.readlink(right):
                raise RuntimeError(f'{right}: stock link mismatch')
            if stat.S_ISREG(info.st_mode):
                with left.open('rb') as src, right.open('rb') as dst:
                    if hashlib.file_digest(src, 'sha256').digest() != hashlib.file_digest(dst, 'sha256').digest():
                        raise RuntimeError(f'{right}: stock content mismatch')


def _directory(root, *parts):
    for part in parts:
        root = root / part
        if not stat.S_ISDIR(root.lstat().st_mode):
            raise ValueError(f'expected a directory: {root}')
    return root


def _dyld_files(root, *, stock=False):
    directory = _directory(root, 'System', 'Library', 'dyld')
    files = {}
    for path in directory.iterdir():
        if not path.name.startswith(('dyld_shared_cache_', 'aot_shared_cache')):
            continue
        if stock and path.name.startswith(_INTEL):
            continue
        if not stat.S_ISREG(path.lstat().st_mode):
            raise ValueError(f'expected a regular file: {path}')
        files[path.name] = path
    if 'dyld_shared_cache_arm64e' not in files:
        raise ValueError(f'{directory}: missing dyld_shared_cache_arm64e')
    return files


def verify_final_dyld(disk, source, sha256, *, in_system):
    """Check the completed disk against the pinned OS cryptex, not an intermediate copy."""
    import trust_gate

    stamp, digest = trust_gate.stable_digest(source)
    if digest != sha256:
        raise ValueError(f'{source}: wrong Cryptex1,SystemOS SHA-256')
    system, preboot, _ = system_targets(disk)
    with _mount_workspace('erhai-dyld-') as tmp:
        with mount_apfs_image(source, tmp / 'stock') as stock:
            expected = {name: (path.stat().st_size, trust_gate.file_sha256(path))
                        for name, path in _dyld_files(stock, stock=True).items()}
        trust_gate.require_stamp(source, stamp)

        def compare(root):
            actual = _dyld_files(root)
            if expected.keys() != actual.keys():
                raise ValueError(f'dyld cache member mismatch: {sorted(expected.keys() ^ actual.keys())}')
            for name, (size, digest) in expected.items():
                path = actual[name]
                copied = path.stat().st_size
                if copied != size:
                    raise ValueError(f'{name}: size {copied}, expected {size}')
                if trust_gate.file_sha256(path) != digest:
                    raise ValueError(f'{name}: SHA-256 mismatch')

        with mount_apfs_image(disk, tmp / 'preboot', selection=preboot[1:]) as mounted:
            cryptexes = _directory(mounted, 'Cryptexes')
            if not in_system:
                compare(_directory(cryptexes, 'OS'))
                return
            link = cryptexes / 'OS'
            if not link.is_symlink() or os.readlink(link) != '/':
                raise ValueError('expected Cryptexes/OS link to /')
        with mount_apfs_image(disk, tmp / 'system', selection=system[1:]) as mounted:
            compare(mounted)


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


def _scan_volume(image, label):
    # Only the repository scanner runs here. Its executable stays in the helper's
    # private directory; stdout and stderr were opened by the invoking user.
    with _mount_workspace(prefix='erhai-scan-') as work:
        scanner = work / 'macho-inventory'
        with _cleanup(scanner.unlink, True):
            _run(['/usr/bin/cc', '-O2', HERE / 'macho_inventory.c', '-o', scanner],
                 cwd=work, env={'PATH': '/usr/bin:/bin', 'TMPDIR': str(work)})
            parent = work / 'image'
            parent.mkdir()
            with _cleanup(parent.rmdir), mount_apfs_image(image, parent / label):
                _run([scanner, './image/' + label], cwd=work, stdout=sys.stdout)


def scan_images(targets, outputs, log_path):
    with Path(log_path).open('wb') as log, tempfile.TemporaryDirectory() as tmp:
        raw = Path(tmp) / 'inventory'
        for (image, label), destination in zip(targets, outputs, strict=True):
            command = _helper_command('scan', image, label)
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

    args = parser.parse_args()
    if args.cmd == 'project':
        _stage_project_root(args.disk, args.overlay_tar)
    elif args.cmd == 'verify-project':
        _verify_project_root(args.disk, args.overlay_tar, args.mounts_file)
    elif args.cmd == 'scan':
        _scan_volume(args.image, args.label)


if __name__ == '__main__':
    main()
