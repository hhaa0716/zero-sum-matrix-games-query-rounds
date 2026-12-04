# 一般有理矩阵与二元矩阵上的查询量与批数

本目录对应第 01 稿的过渡区间。对未知的任意秩有理收益方阵（每个条目在 `[0,1]` 内）和二元收益方阵，分别考虑估值、策略与联合任务。每张输入的成功概率至少为 `2/3`。不同维度可采用不同私有随机源；一个批数上限须适用于全部正维度。

先固定 `a,s`，再令矩阵维度 `n` 增大。查询数 `n^(1+a+o(1))` 表示对任意固定 `ε>0`，从某个维度起，最坏输入的期望查询数至多 `n^(1+a+ε)`。固定 `s=1/k²` 时，估值容差为 `1/(2k²)`，策略满间隙容差为 `1/k²`。

## 从哪条证明读起

| 问题 | Lean 文件与声明 |
| --- | --- |
| 固定精度和指数余量后，最优批数如何变化？ | `FrontAllPrecision.lean` 中的 `Paper01.FrontAllPrecision.optimal_bounds` 和 `FrontBitAllPrecision.lean` 中的 `Paper01.FrontBitRates.optimal_window`。对 `0≤a<1`、`0<s<1`，两个输入类与三项任务的最小可行批数均为 `Θ(1/√(s max{a,s}))`，比较常数对两个参数统一。`FrontBatchOpt.lean` 中的 `power_curve` 给出 `a=s^γ` 时，小精度下随 γ 变化的幂次。 |
| 两尺度算法如何接入原查询模型？ | `FrontUpperMain.lean` 中的 `execution` 给出查询规则、解码器、同次运行的输出保证和逐路径预算，`algorithm` 分别接入估值、策略和联合任务。 |
| 指定批数后，在多大维数上成立查询下界？ | `FrontPointwise.lean` 与 `FrontDeadlineCost.lean` 中的 `every_dimension` 分别给出多段构造下界和平方根批数约束下的查询下界。条件和常数先于相应的算法及私有随机带选定。 |
| 批数常数与所需正指数余量如何联系？ | `FrontInverseMain.lean` 中的 `required_bounds` 给出精度充分小时的反向估计。`FrontSquareRoot.lean` 中的 `square_root_iff` 给出精度变化时的平方根批数判别。 |
| 边界参数怎样处理？ | `FrontQuadraticOpt.lean` 中的 `rational_least`、`binary_least` 给出 `a=1`、`0≤s<1` 时的一批最优结论。`FrontCoarseZero.lean` 中的 `family` 给出 `s=1` 时的零批规则。 |

`project/` 是附加的 Lean 工程，使用两级上方的 `formal/project/` 作为基础依赖。论文所用的实际查询规则、真实策略间隙、逐输入成功事件和期望查询预算的原定义都可以在基础工程中找到。扩展工程的根审计文件 `FrontierOverlayAudit.lean` 集中列出本轮的公开入口。`reproduce/source-lock.json` 记录冻结的源文件和主定理名称，`evidence/verification.json` 记录编译退出状态、公理检查和重新执行内核检查的模块。

编入本次工程的 `PairPadGame` 与 `PairMappedQuery` 沿用百分之一精度工程中的行动复制及查询模拟。冻结清单列明两者的已有来源。

## 复现

完整解压总包。已有锁定版本的 Lean 和第三方依赖时，可在本目录的 `project/` 中运行 `lake --no-cache build`。使用本地依赖缓存的干净重建及额外内核重放命令见 [复现说明](reproduce/README.md)。

`experiments/` 的 Python 3 脚本只依赖标准库。依次运行 `python -B product_chain.py`、`python -B binary_lift.py`、`python -B check_two_scale_mask.py` 和 `python -B nested_centers.py`，可分别复核有限困难分布与自适应查询、二元复制块的收益与策略投影、两尺度采样的未读区质量，以及旧算法同一行多次违规的例子。各自的对照输出为 `product_checks.txt`、`binary_lift_checks.txt`、`two_scale_mask_checks.txt` 和 `checks.txt`。

上一轮精度 `1/100`、其他参数固定时的 201–203 批窗口及当次验证记录保存在相邻的 `../one-percent/`。该问题的查询预算是近线性的。本轮临界精度族同时指定 `s=1/k²` 和查询指数 `1+1/k`，两处批数比较使用各自的预算与量词。
