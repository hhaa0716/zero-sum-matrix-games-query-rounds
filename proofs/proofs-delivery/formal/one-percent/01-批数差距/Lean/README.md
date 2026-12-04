# 01 批数界 Lean 补充工程

本目录是已交付的 `Lean01-NearLinear-Complete/lean` 工程的补充包。将 `01-批数差距` 和 `Lean01-NearLinear-Complete` 两个文件夹置于同一目录。在当前 `Lean` 文件夹运行 `lake build` 即可核验清单中的所有定理。工具链和依赖版本固定在随附的 Lake 文件中。

`TunedUpper.complete` 在 \(1/K<s\) 时给出真实原模型算法的 \(2K+1\) 批上界。`TunedOriginal.nonreciprocal_window` 给出倒数非整数的精度下，估值和满鞍点间隙任务各自的三批区间。这两个名字均位于 `BinaryReduction` 命名空间。

`MixtureObstruction.lean` 中的反例刻画指定局部鞍点序列的重新加权策略，在特定阶段输出机制中给出限制。

`verification.json` 列出各个新增定理的完整名称、公理依赖、源码摘要及核验所用的基包。`kernel-replay.txt` 记录对新增模块的独立内核重放。

`BinaryReduction.FloorUpper.admissible` 对每个正精度给出统一的上界 $2\lfloor 1/s\rfloor+3$，同时涵盖估值和策略任务。

**当前完整 Lean 区间。** 当 $0<s<1/4$ 时，`BinaryReduction.VerifiedWindow.window` 把两个任务各自的最优批数限制在 $[2\lceil 1/s\rceil-1,2\lfloor 1/s\rfloor+3]$ 内。`BinaryReduction.VerifiedWindow.one_percent` 专门给出 $s=0.01$ 时的 $[199,203]$。进一步的 201 批候选下界见配套书面证明。

以 `Guard` 开头的模块核验困难实例的具体性质。

- `GuardPayoffs` 证明基础构造的两个值和策略质量约束。
- `GuardCollision` 证明第一批固定地址与隐藏行列位置相撞的概率。
- `GuardReplay` 证明逐批转录、真实矩阵答复与模拟过程的对应关系。
- `GuardTraceRisk` 证明有总查询额度的自适应轨迹中，累积的碰撞概率界。
- `GuardHardRisk` 证明固定随机带、截断查询额度时的估值和策略成功率界。
- `GuardExpected` 证明把截断轨迹的成功率界转为原始私有随机带模型中的最坏输入期望查询不等式。
- `GuardScale` 证明满足带隐藏集合下界所需的取整层数和尺度参数。
- `GuardForced` 证明在原模型、固定精度、近线性期望查询预算下，两项任务各自需要的批数下界。
- `GuardNoiseRisk` 证明带扰动构造中使用的分层比例、末层与风险预算不等式。
- `GuardNoisePayoffs` 证明在给定计数条件下，带扰动的二元矩阵的值与满鞍点间隙证书。
- `GuardPairPayoffs` 证明在末端双集合的计数和覆盖前提下，构造的二元表所满足的收益结论。
