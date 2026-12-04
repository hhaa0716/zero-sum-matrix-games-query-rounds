# 附录 J 的秩约束证明 / Rank-constrained entry queries

## 与原查询模型相接的定理

| 位置 | 声明 | 量词与保证 |
|---|---|---|
| J.1 | `RankCheck.OriginalPivot.joint_end_to_end`（`bridges/PivotOriginal.lean`） | 对每个正维数和公开秩上界 r，存在同一个查询规则与解码器。对每张实秩至多 r 的有理方阵，固定运行 2r 批，返回真实博弈值与一对满间隙为零的策略，记录中的查询次数至多 2nr(r+2)。达到叶节点后的批为空。 |
| J.4.1 | `RankCheck.TwoLines.complete`（`bridges/JointTwoLine.lean`） | 对每个 n > 0、公开 δ ≥ 0，同一个确定性算法在每张承诺矩阵上读两批、恰 2n−1 个条目，给出满间隙至多 4δ 的纯策略和误差至多 2δ 的估值。输入是逐格非负有理矩阵；隐含见证是任意符号的实秩至多一矩阵，逐格误差至多 δ。 |
| J.4.1 估值下界 | `RankCheck.OneBatch.lower`（`bridges/OneBatchRank.lean`） | 对二元、实秩至多一的输入，至多一批、逐输入成功概率至少 2/3、估值误差严格小于 1/2 的私有随机算法，其最坏输入期望预算 q 满足 n²/3 ≤ q。 |
| J.4.1 策略下界 | `RankCheck.OneBatch.strategy_lower`（同上） | 同一输入类上，满间隙上界 s < 1 时，至多一批的策略算法满足 2n²/3 ≤ n/(1−s)+q。两个下界分别量化算法与解码器。 |

另有以下可直接检查的声明。

* `RankCheck.TwoLines.grid_complete`（`bridges/TwoLineGrid.lean`）处理网格。若条目属于步长 1/h 的网格且 4δ < 1/h，同一执行返回真正的纯鞍点及其交格的有理收益。该交格确实出现在已读记录中，其收益恰为博弈值。
* `RankCheck.OneBatch.value_paid_lower` 与 `strategy_paid_lower`（`bridges/TwoLinePaid.lean`）直接按不同物理地址计费。解码器仍接收含重复查询与完整有序答案的原记录。在至多一批的条件下，地址数只依赖私有随机带。
* `RankCheck.TwoLineOptimal.exactly_two`（`bridges/TwoLineOptimal.lean`）给出统一的维数阈值。对每个固定 C > 0，在每个充分大维数 n，取 s = 1/ln n、δ = 1/(20 ln n)。两批算法的逐路径费用 2n−1 至多为 Cn(ln n)³。对每张承诺矩阵进行估值或求策略的算法，各自在原模型最坏输入期望预算下排除一批。对于可重复请求的算法，`TwoLinePaid` 给出相同的有限维下界；通用定理 `Paper01.FirstReadNormalForm.normalize` 也保证去重后保留逐路径输出。

精确秩算法从已经读到的整行和整列构造插值矩阵，并用短支撑鞍点确定下一批的地址。Lean 实现在扫描区块上找不到残差时返回；仍有残差时增加主元。主元数达到 r 后插值已经精确，直接返回。该实现给出正文 2r+1 批结论的加强。控制器只从已读的有理数记录计算下一批地址。实数混合策略和任意批间计算沿用原模型。下界的 `SparseMatching.Performance` 包括成功事件可测、查询数可积及逐输入的两个界。

## Source replay

From the proof package root, run the following command with the pinned Lean 4.33.1 toolchain and the nine dependency checkouts and compiled libraries named in the lockfile. The output directory must be new.

```console
python -B verify_extensions.py --project RankLean --bin LEAN_BIN --packages PACKAGES --out ../recheck-rank
```

By default this builds the required historical model imports from their distributed sources. To reuse the verified historical objects, append `--frozen-objects ../recheck-01/build/objects`. The verification driver treats `RankCheck/` as a module namespace and `bridges/` as a source root. It strictly compiles all shipped extension modules, replays each module with the Lean kernel, and collects and checks all theorem axioms against `propext`, `Classical.choice` and `Quot.sound`. A default Lake build of the algebra library covers a smaller set of modules.

The declarations above use the paper's original rational-answer transcripts, maximin value and full saddle-point gap. The exact-rank implementation uses a residual test on the queried support block and skips the final scan when it has certified the full rank. The nonnegative near-rank-one input may be close to a signed real witness. Both lower bounds quantify over private random tapes and require success on every promised input.

The fixed-grid corollary certifies that the reported saddle-point payoff occurs in the charged transcript. The two dedicated one-batch lower bounds count distinct addresses, even if the raw decoder receives repeated answers. The logarithmic specialization fixes the budget constant before choosing a common dimension threshold.

## 本次独立回执

`evidence/independent-replay/core-audit.json` 保存十四个模块的源码哈希、对象哈希、内核重放和逐项公理表。`core-inputs.json` 是这一轮选定源码与模型依赖的校验清单。四个后续模块各有同名子目录，列出它们的源码和对象哈希、编译与内核日志及逐项公理表。其 RankLean 依赖使用本轮重新构建的对象。全包的重建命令会重新核对当前完整交付清单，并覆盖上述全部模块。
