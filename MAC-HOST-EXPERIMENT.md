<!-- SPDX-License-Identifier: BSD-2-Clause-Patent -->
# Apple Silicon Mac 构建实验 · v0.10.2

**这是一次实机验证的源码快照，供审阅，不是可刷机的镜像，也不是上游支持的构建方式。** 本分支通过补丁保存原型，直接检出不会改变项目构建行为。设计讨论：[上游 #260](https://github.com/yzddmr6/onepluspad-2pro-macos/issues/260)。

## 复核补丁

先将同目录的 [mac-host-v0.10.2.patch](./mac-host-v0.10.2.patch) 另存至干净源码目录的上一级。在官方 v0.10.2 源码目录核对基线并检查补丁（仅检查，不应用）：

```sh
git rev-parse HEAD
# 2e1206b2e101802e85bbc3bed022e8c710e6ea5b
git apply --stat ../mac-host-v0.10.2.patch
git apply --check ../mac-host-v0.10.2.patch
```

补丁 SHA-256：`1cae246417cdcfabd92d96896bf7cc508e1eeb92ef470b0c2ec578d909cec7a8`。在上述版本的干净源码上应用后，9 个文件与实测原型逐字节一致（+288 / −16）。不保证能直接应用到 dev 或其他发布版。

## 改动和验证范围

- 构建入口在 Mac 上需要显式选择实验模式（`ERHAI_MAC_LAB=1`）及源码目录旁的 `mkapfs`。系统盘使用原生 APFS 挂载、写入、只读回查和卷清单扫描，仅覆盖标准 Preboot 布局。
- 2026-12-15，在 Apple Silicon Mac 上完成内核、固件、系统盘、安装包构建与离线验证。一台 OPD2413 使用 Android + macOS 布局，Android 96 GiB。此前中断的安装先恢复了本机备份中的 ESP 身份文件，再由保留安卓模式重装；分区表没有变化，临时试启动和正式引导分区读回校验通过，已进入 macOS 桌面。这不是从空白设备全新安装的测试。
- 尚未验证单 macOS 布局、非默认 Cryptex 配置、其他机型、iCloud 同步或 Linux 输出等价性。共享的稀疏复制和 mkapfs 调用也有变化，不能假设 Linux 不受影响。
- 原型涉及需要管理员权限的本地镜像挂载和文件写入。未完成特权边界审查、异常退出清理和完整回归测试。不要直接以管理员身份运行整套构建，不要对物理磁盘或不可信输入使用此原型。
- 仅分享源代码和说明，不含 Apple 输入、固件、系统镜像、设备标识、个人配置或原始日志。使用 OpenAI Codex 辅助整理。

## 实验所用的辅助脚本（独立于上述补丁）

下方为实验中使用的 `compile_mk.py` 原文，供复核，不集成到项目入口。脚本所在目录与项目源码目录的上一级相同，同级需有 `apfsprogs` 源码（版本见项目 `pins/image-tools.lock.toml`）。脚本仅从指定提交导出源码，不使用工作树修改。原型硬编码了相邻旧版本目录的相对路径；引用的 `image/patches/apfsprogs-root-owner.patch` 已比对，与 v0.10.2 对应文件逐字节相同。此路径依赖尚未整理成通用构建接口。第三方代码及补丁按各自许可使用。

```python
"""Build mkapfs for a Mac, only for regular scratch files, never block devices."""
from pathlib import Path
import subprocess as sp, tempfile, shutil
root=Path(__file__).resolve().parent
src=root/'apfsprogs'
assert sp.check_output(['git','-C',src,'rev-parse','HEAD'],text=True).strip()=='1bd1c1c2140d13d1b6d2e03379316572bee70aa3'
with tempfile.TemporaryDirectory(dir=root) as d:
 p=Path(d)
 sp.run(['git','-C',src,'archive','-o',str(p/'src.tar'),'HEAD'],check=True)
 sp.run(['tar','-xf','src.tar'],cwd=p,check=True)
 sp.run(['patch','-p1','-i',str(root.parent/'onepluspad-2pro-macos-0.9.1/image/patches/apfsprogs-root-owner.patch')],cwd=p,check=True)
 f=p/'include/apfs/types.h'
 f.write_text(f.read_text().replace('#include <linux/types.h>','''#include <stdint.h>
typedef uint16_t __le16;
typedef uint32_t __le32, __be32;
typedef uint64_t __le64;
#if __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__
#error "Requires little-endian CPU"
#endif'''))
 f=p/'mkapfs/mkapfs.c'
 s=f.read_text().replace('#include <linux/fs.h>','#include <uuid/uuid.h>').replace('u64 size;','').replace('ssize_t ret;', 'uuid_t id;')
 s=s[:s.index('if (ioctl(')]+'fatal("only scratch files supported");\n'+s[s.index('\n}',s.index('if (ioctl(')):]
 s=s[:s.index('/* Linux provides randomly')]+'''uuid_generate_random(id);
 uuid_unparse_lower(id, uuid);
 '''+s[s.index('return uuid;'):]
 s=s.replace('open(filename, O_RDWR)', 'open(filename, O_RDWR | O_NOFOLLOW)').replace('fd_tier2 = open(optarg, O_RDWR);','fatal("no fusion mode");')
 f.write_text(s)
 (p/'mkapfs/version.h').write_text('#define GIT_COMMIT "1bd1c1c2"\n')
 sp.run(['clang','-O2','-Wall','-Wno-address-of-packed-member','-fno-strict-aliasing','-Iinclude',*sorted((p/'mkapfs').glob('*.c')),'lib/checksum.c','lib/parameters.c','-o',root/'mkapfs'],cwd=p,check=True)
```
