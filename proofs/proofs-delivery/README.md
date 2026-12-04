# 论文 01 的 Lean 证明、声明范围与复核

本包保存论文《零和矩阵博弈的最优查询批数》的冻结工程、本次增加的证明及其核验材料。先读 [定理与证据索引](evidence/registry.md)，再打开对应的 Lean 声明。索引分别注明输入类、成功事件、费用量词与附加假设。原工程按文件名查找的总入口是 [冻结源码说明](formal/README.md)。

## 核对下载内容

需要 Python 3.11 或更新版本。从本目录执行以下命令。完整性检查对交付清单中的文件逐一重算 SHA-256，包括源码、工具链锁、核验程序和记录。第二条命令列出各组证明的范围。

```console
python -B verify.py integrity
python -B verify.py list
```

## 从源码重建

本地准备 Lean 4.33.1、Git 及与 [归档清单](formal/project/lake-manifest.json) 一致的九个第三方依赖。Lean 提交为 `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`，mathlib 提交为 `0df444a360eaa60ab8c11dca51a86af692955474`。已有匹配缓存时可离线复核。首次准备缓存时可在 `formal/project` 的工作副本中执行 `lake exe cache get`。以下命令的 `LEAN_BIN` 和 `PACKAGES` 分别替换为本机工具链的 bin 目录以及该缓存的 .lake/packages 目录。运行时另选新工作目录，保留包内现有证据。

```console
python -B verify.py historical --bin LEAN_BIN --packages PACKAGES --work ../recheck-01 --jobs 2
python -B verify_extensions.py --project CurveLean --bin LEAN_BIN --packages PACKAGES --frozen-objects ../recheck-01/build/objects --out ../recheck-curve
```

第一条命令从空的本地对象目录编译冻结工程，再做内核重放，另行重建首次读取计费的模型桥接。第二条命令的工程名可改为 `CappedLean`、`EndpointLean`、`ExtensionCheckLean`、`FareyLean`、`RankLean`、`SingleLog`、`TightWindowLean`。每次使用新的输出目录。各扩展的说明、独立复核程序和已归档的运行输出均在 `extensions` 对应子目录中。核验器按源码导入查找本项目、同包兄弟扩展与冻结工程，核对依赖提交及有回执的对象。外部 mathlib 及其依赖缓存是重放的前提。`formal-audit` 保存重建和核验的具体实现及本次可查的运行记录。

## English guide

Start with the [statement and evidence index](evidence/registry.md) and the Lean declarations linked there. `formal/` retains the frozen projects, their dependency locks and historical receipts. `extensions/` contains the new source packages. The quantifiers differ among a pathwise budget, a worst-input expected cost, and an input-specific joint success event. A conditional lemma establishes its implication under the hypotheses in its type. A finite enumeration certifies the examples it checks.

Use Python 3.11+, Git and the exact Lean and mathlib revisions given above. Run `verify.py integrity` after extracting the archive. For a source rebuild, replace `LEAN_BIN` and `PACKAGES` in the commands with your Lean executable directory and the pinned dependency checkouts with their compiled libraries. The historical build provides the local objects for the extension command. Each output directory must be new.
