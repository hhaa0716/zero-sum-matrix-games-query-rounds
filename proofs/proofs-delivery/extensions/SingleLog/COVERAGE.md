# 定理 B 的 Lean 声明及量词 · Theorem B in Lean

所有下述公开声明均位于命名空间 `Paper01.SingleLog`。输入维数 n ≥ 1。记 Δ = s(T−1)−1，d = T(K+1)，K 由 [Parameters](SingleLog/Parameters.lean) 的 `samples` 定义。下列同名定理分别位于 `ScannerMain` 和 `ZeroBranchPublic`。前者的查询量上界逐随机路径成立，后者按各固定输入的期望计费；二者的批数上界均逐路径成立。

The following public theorems have namespace prefix `Paper01.SingleLog`. The dimension is positive. Write Δ = s(T−1)−1 and d = T(K+1), where K is `Parameters.samples`. Both `ScannerMain` and `ZeroBranchPublic` provide the named conclusions. Read payment bounds as pathwise for the former and as expectations on each fixed input for the latter.

| 声明 / Theorem | 参数 / Conditions | 批数至多 / Batches | 查询量至多 / Paid entries |
| --- | --- | --- | --- |
| `joint` | s ≥ 0, integer T ≥ 2, 0 < Δ ≤ 2 | 2T−1 | min(n²,45nd) bounded error; min(n²,15nd) zero error |
| `tradeoff` | 同上 / as above | 2T−1 | 26640 n T² ln(2n)/Δ² |
| `window` | 0 < s ≤ 1 | 2⌈1/s⌉+3 | 426240 n ln(2n)/s⁴ |
| `classical_budget` | 0 < s ≤ 1, 0 < γ ≤ 1 | 2⌈(1+γ)/s⌉+1 | 426240 n ln(2n)/(γ²s²) |

两个模块还有 `classical_all_margins`，对任意 γ > 0 采用表内批数上限，在费用式中用 min(γ,1) 替换 γ。每一行仍有逐路径 n² 上限。表内的 `window` 是五批窗口的上端，下端由单独的二元下界定理给出。

For any γ > 0, `classical_all_margins` keeps the displayed batch cap and replaces γ by min(γ,1) in the payment bound. The deterministic n² cap remains available throughout. The `window` statement proves the upper endpoint of the five-batch window. The matching comparison uses a separate binary lower-bound theorem.

## 证明入口 / Reading the proof

| 要核对的步骤 / Obligation | Lean entry |
| --- | --- |
| 乘法权重的逐前缀对数界、跨阶段累计及取整参数 / Pathwise updates, accumulation and rounded parameters | [PrefixLogWeight.prefix_bound](SingleLog/PrefixLogWeight.lean), [SpecialistPrefix.bound](SingleLog/SpecialistPrefix.lean), [SpecialistRates.regret_bounds](SingleLog/SpecialistRates.lean) |
| 实际轨迹上的精度证书 / Joint certificate along the scanner trajectory | [ScannerQuietBounds.certificate](SingleLog/ScannerQuietBounds.lean) |
| 删去未保护槽后的重放、双留出与矩形费用 / Deletion replay, two held-out slots and rectangle payment | [ScannerDeletion](SingleLog/ScannerDeletion.lean), [ScannerSampleMoment](SingleLog/ScannerSampleMoment.lean), [ScannerJointMoment](SingleLog/ScannerJointMoment.lean) |
| 批内不可适应的查询、解码和硬预算 / Actual batched protocol, transcript decoder and hard cap | [ScannerProtocol](SingleLog/ScannerProtocol.lean), [ScannerMain.HasJointAlgorithm](SingleLog/ScannerMain.lean) |
| 逐路径精度与期望费用 / Pathwise accuracy and expected payment | [ZeroBranchPublic.HasJointAlgorithm](SingleLog/ZeroModel.lean), [GuardedMain.protocol](SingleLog/GuardedMain.lean), [ZeroBranchPublic.joint](SingleLog/ZeroBranchPublic.lean) |

## 原模型桥 / Bridges to the paper’s task interface

完整分发包中，`extensions/SingleLog/bridges/ScannerOriginalModel.lean` 的 `bridge`、`window`、`classical_budget` 把有界错误结果接入 §10 接口。该桥的 `Shared` 量化二元输入，对同一条记录给出估值与策略的联合成功事件，并推出两项 `NearModel.HasAlgorithm`。一般有界有理方阵的逐路径费用和逐输入联合成功直接见 `ScannerMain.HasJointAlgorithm`。

For bounded error, the original-model bridge instantiates the shared-event and marginal §10 tasks on binary matrices. The public scanner theorem itself quantifies over all bounded rational matrices.

`extensions/SingleLog/bridges/ZeroOriginalModel.lean` 的 `joint`、`window`、`classical_budget` 将零错误协议接入原模型。它的 `Shared` 对所有 [0,1] 有理方阵要求每条带同时达标，并用同一协议的记录定义期望付费。配套的两个 `NearModel.HasAlgorithm` 保留 §10 原有的二元输入域。每次可以把各自入口的 `Shared` 与 `OriginalTasks` 展开检查这些量词。

For zero error, the bridge’s `Shared` statement quantifies over bounded rational matrices and gives both outputs on every tape. Its expected number of paid entries is calculated from that protocol’s transcript. The two associated `NearModel.HasAlgorithm` marginal statements use the binary domain of the original §10 definition.

这些入口核验 A.6.1 的联合上界。论文其他章节的证明状态见全稿核验索引。These entries establish the joint upper bounds of Appendix A.6.1. Consult the paper-wide index for the other sections.
