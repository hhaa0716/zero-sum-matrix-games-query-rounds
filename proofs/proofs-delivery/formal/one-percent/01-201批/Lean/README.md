# 百分之一精度下的批数下界

在与 `01-批数差距`、`Lean01-NearLinear-Complete` 同级的目录下解压 `01-201批` 工程，进入其 `Lean` 目录运行 `lake build`。

`BinaryReduction.PairEndToEnd.one_percent` 分别约束近线性查询预算下两项任务的最优批数。当精度为 0.01 时，估值允许绝对误差 0.005，策略允许满鞍点间隙 0.01。两个最优批数均在 201 至 203 之间。

`Paper01.PairUniform.one_percent` 给出定量查询下界。存在常数 c > 0 和 N，使任意 n ≥ N、任意至多 200 批的随机算法，若能完成上述任一项任务，其逐输入期望查询预算 q 均至少为 c n^(1+1/990)。c 和 N 可同时用于所有此类算法和全部这些维数。

这里 q 是对该维数所有二值输入通用的期望查询上界，每个输入的成功概率至少为 2/3。参数表在 `PairSharperScale.lean` 中。`PairSharperPointwise.certificates` 把这些参数代入有限的二值矩阵实验，`PairUniform.one_percent` 再把结论从完全幂维数推广到全部充分大的维数。

默认构建目标 `Pair201Audit.lean` 用原始查询模型中的精确陈述核对主定理类型。`axioms.txt`、`kernel-replay.txt` 与 `verification.json` 分别记录公理依赖、内核重放和交付文件摘要。
