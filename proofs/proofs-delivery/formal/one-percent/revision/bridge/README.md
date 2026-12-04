# 原稿六种任务在百分之一精度下的窗口

`PairWholeWindow.lean` 在原整合工程的 `WholeWindow.Admissible` 与 `WholeWindow.optimal` 上证明两个结果。`BinaryReduction.PairWholeWindow.lower` 对二元及一般有理输入的估值、策略和联合任务，均给出 201 批下界。`BinaryReduction.PairWholeWindow.one_percent` 将该下界和原 203 批上界合并，最小可行批数由 `WholeWindow.optimal_isLeast` 确定。

联合任务只使用原模型规定的联合成功事件的可测性。证明先固定随机带和截断上限，在有限困难输入族上比较联合成功与估值成功的个数，再对原联合事件取平均。估值容差为 $1/200$，策略的满鞍点间隙容差为 $1/100$。

## 本机复跑

从完整源码包解压，保留各目录的相对位置。先依次在 `01-general/formal/project`、`01-general/formal/one-percent/01-批数差距/Lean` 和 `01-general/formal/one-percent/01-201批/Lean` 运行 `lake build`。如尚未安装固定依赖，可先在对应项目获取 mathlib 缓存。也可以按照前序工程说明，使用已有依赖在本地离线构建。

在本文所在目录运行以下命令，需要 Python 3、Git 和发布版 Lean 4.33.1。

```text
python replay_bridge.py --out replay-bridge
```

输出目录须为一个新目录。若 Lean 可执行文件不在 PATH 上，可加 `--lean-bin "<Lean 4.33.1 的 bin 目录>"`。另存外部依赖时，可加 `--packages "<九项锁定依赖的 .lake/packages 目录>"`。若在其他位置编译两个前序工程，可用 `--formal-cache` 指定已构建的全文工程，用 `--pair-workspace` 指定含已构建两项附加工程的根目录。所有选项见 `python replay_bridge.py --help`。

脚本核对九项固定依赖的提交、前序缓存旁的源文件和两个工程共用的 114 个文件。它将每个名字的编译模块只放一份到独立导入目录，用空输出目录从源码编译桥接定理，核对两个公开声明的公理清单，并以 LeanChecker 的 `replayFromImports` 重放本模块的声明。成功后可在输出目录找到 `verification.json`、前序模块清单、编译日志和内核重放日志。正式复核使用的前序对象来自已通过整稿冷构建的 286 模块、已核对源码的批数差距工程以及本轮从空本地输出编译的 Pair201 工程。本步骤单独重编、重放的是桥接模块。
