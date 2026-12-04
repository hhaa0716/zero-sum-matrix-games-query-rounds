# 百分之一精度结果的独立复核

上一级目录中的四个源码工程来自同一份交接压缩包。两个基础工程固定了查询模型、原近线性协议及已有界。`01-201批/Lean` 和 `01-201批/Upper` 分别证明新的原精度下界和三种上界。本次另用 `bridge/` 将精度为百分之一时的批数结论接入现稿两个输入类和三个任务的统一定义。

## 读定理

- `Paper01.PairUniform.one_percent` 给出每个充分大维度、统一正常数及阈值下的最坏输入期望查询下界。估值和策略分别用原查询模型的各自任务来陈述。
- `BinaryReduction.PairEndToEnd.one_percent` 直接陈述二元输入上两个单项任务的最小可行批数窗口。
- `BinaryReduction.VanishingSlack` 内的定理给出 201 批和趋于零的正余量。`BinaryReduction.ObservedRange.end_to_end` 将可从查询记录判定的 201 批停止条件接到 203 批算法。`BinaryReduction.GridPromiseRule.complete` 使用对真实博弈值的网格隔离承诺。
- 现稿统一定义与新窗口之间的声明、证明和复现入口见 `bridge/`。补充工程所用精度是 $s=1/100$。任意 $0<s<1/4$ 的原五批窗口及其在零点的右极限见 `formal/project/` 中的 `WholeWindow` 和 `WindowLimitAll`。

## 重建

使用 Python 3.11 或更新版本及项目锁定的 Lean 4.33.1。若使用本机已有依赖缓存，Git 检出目录须与 Lake 清单指定的九个版本一致。在本目录可先检查源码。

```text
python verify_sources.py
```

该命令核对四个工程的交接文件与内部清单、相对路径依赖，以及整合稿中重名模块的内容。用 `--packages` 可同时核对第三方依赖当前检出的提交。可在全新的本地输出目录重建两个补充工程。

```text
python lower/replay_lower.py --tree .. --lean-bin "<Lean 4.33.1 的 bin 目录>" --packages "<固定版本的 .lake/packages>" --out "<新的下界构建目录>"
python upper/replay_upper.py --sources .. --lean-bin "<Lean 4.33.1 的 bin 目录>" --packages "<固定版本的 .lake/packages>" --out "<新的上界构建目录>"
```

也可在 `../01-201批/Lean` 和 `../01-201批/Upper` 中分别执行 `lake build`。保留四个源码包的相对目录。独立重放脚本将保存实际的构建日志、公理清单和每个模块的重放结果。桥接工程的构建说明在 `bridge/`。

本次本机从新增下界工程与上界工程各自空的本地构建输出开始。依赖所用的已验证旧工程和固定版第三方缓存见 `evidence/` 内分工程的记录。每个新增数学模块均单独由 LeanChecker 重放。`evidence/verification.json` 汇总全部步骤，`evidence/upstream-inventory.json` 保留完整交接包及其 220 个成员的 SHA-256。
