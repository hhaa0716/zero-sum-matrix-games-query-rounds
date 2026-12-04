# 复查本轮的查询复杂度证明

解压后应保留 `01-general/formal/project` 和 `01-general/formal/frontier/project` 的相对位置。前者是已经过单独冷构建的 286 模块基线；后者包含本轮新增的证明及审计入口。

## 直接编译

在本轮的 `frontier/project` 中运行以下命令。项目固定 Lean 4.33.1，首次准备依赖和官方缓存需要网络。

```text
lake exe cache get
lake build
lake env lean FrontierOverlayAudit.lean
```

## 使用已缓存的外部依赖离线重建

在 `frontier` 目录中运行。将示例中的工具链和依赖缓存目录替换为本机路径，并使用一个尚不存在的输出目录。

```powershell
python ./reproduce/replay_frontier.py --lean-bin LEAN_BIN --packages LOCKED_PACKAGES --out ./fresh-verify
```

默认从源码构建所需的本地基线依赖。本机发行核验曾完成对 286 个基线模块的单独冷构建，之后在这次运行中通过 `--base-cache 路径` 复用其编译结果。若自行提供该选项，脚本会对照源配置和模块指纹，再将构建缓存复制进隔离目录。九个外部依赖的提交亦逐项核对。

输出位于 `fresh-verify/evidence`。脚本从空的本轮构建目录对所有新源运行 `lake --no-cache build`，将警告当作错误。它读取环境登记的全部新增公开定理，分别输出依赖公理，检查提交的主要定理清单，并对全部新增数学模块执行 LeanChecker 的内核重放。最后生成 `verification.json`。源代码、入口及哈希见 `reproduce/source-lock.json`。
