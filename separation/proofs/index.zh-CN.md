# 第十四版主文与 Lean 入口

页码来自本版中英文主文的 LaTeX 交叉引用，顺序为中文、英文。表中按定理 1、轮数定理 A 至 C 和编号 2 至 24 排列。相同编号下可能需要把几个声明连用。可在 [Claims.log](lean-add13/evidence/Claims.log) 搜索主表最后一列中的全名，查看量词和公理。这个索引只做定位。

| 编号 | 中 / 英 | 论文内容 | 第十三版日志中的声明 |
|---|---:|---|---|
| 1 | 3 / 3 | 查询分离和统一策略界 | `Review.Manuscript.theoremOne` |
| A | 28 / 29 | 查询指数与自适应轮数 | `Review.Manuscript.theoremA`<br>`PublicRounds.theoremA_balanced` |
| B | 28 / 29 | 最优轮数的窄区间 | `Review.Manuscript.theoremB`<br>`Review.Manuscript.uniform_limit` |
| C | 29 / 30 | 指定预算下的统一轮数界 | `Review.Manuscript.theoremC`<br>`RoundBudget.theoremC` |
| 2 | 10 / 10 | 全精度单侧策略下界 | `RangeProof.precise` |
| 3 | 10 / 10 | 互补行的值与拟合 | `Edge2.Exact.lemma3` |
| 4 | 11 / 11 | 列质量不能集中 | `Edge2.Exact.lemma4` |
| 5 | 13 / 13 | 逐阶段模拟和区间后悔 | `Review.Engine.Paired.Controller.lemma5`<br>`Review.Engine.Paired.Controller.finish` |
| 6 | 15 / 15 | 联合筛查上界 | `Review.Scan.theorem6`<br>`Review.Scan.vanishing` |
| 7 | 15 / 15 | 指定标签的逐前缀保证 | `Review.Scan.OpenRule.lemma7_open`<br>`Review.Scan.OpenRule.bills`<br>`Review.Scan.lemma7`<br>`Review.Scan.fraction_zero`<br>`Review.Scan.OpenRule.failure_zero` |
| 8 | 17 / 17 | 直接联合算法与有理随机带 | `Review.Manuscript.Direct.theorem8`<br>`Review.Manuscript.FiniteLaw.theorem8`<br>`Review.PaperOnline.LP.feasible`<br>`Review.PaperOnline.LP.works`<br>`Review.PaperOnline.LP.dimensions` |
| 9 | 17 / 18 | 在线比较与一般滤过 | `Review.PaperOnline.lemma9`<br>`Review.PaperOnline.lemma9_conditional` |
| 10 | 20 / 20 | 自适应估值下界 | `Matched.value_lower`<br>`Matched.paper_lower` |
| 11 | 23 / 23 | 变精度估值的批数 | `Review.Fine.theorem11` |
| 12 | 25 / 25 | 指定集合与少量例外 | `Review.rational12` |
| 13 | 27 / 28 | 固定精度的预算权衡 | `Review.Manuscript.theorem13`<br>`RoundBudget.theorem13` |
| 14 | 36 / 37 | 粗精度阶梯 | `RoundBudget.theorem14_complete`<br>`Review.Stair.theorem14`<br>`Review.Stair.theorem14_boundary` |
| 15 | 39 / 40 | 跳点下界 | `Edge2.Coarse.Stair.Boundary.critical` |
| 16 | 42 / 42 | 附录 A 的批处理 | `Review.theorem16`<br>`Complexity.appendixA` |
| 17 | 46 / 46 | 实数矩阵的估值上界 | `Bandit.RealInput.proposition17` |
| 18 | 48 / 48 | 估值的统一下界 | `Complexity.exceptional`<br>`J5Hard.stopping` |
| 19 | 50 / 51 | 固定重量抽样的凸包 | `J5Hull.hull` |
| 20 | 51 / 52 | 一次对数比的估值下界 | `Review.Manuscript.Printed.theorem20` |
| 21 | 58 / 59 | 在线比较下界 | `Review.PaperOnline.proposition21` |
| 22 | 60 / 61 | 受支配向量的抽样表示 | `Review.lemma22_sampling` |
| 23 | 61 / 62 | 嵌套集合的累计截断 | `Review.lemma23_centers`<br>`PaperChecks.lemma23` |
| 24 | 68 / 71 | 初始抽样槽的删除重放 | `Review.lemma24_slots`<br>`Paper01.SingleLog.PaperSlots.lemma24` |

## 读表时的四个注意点

- 定理 1 的统一查询上界沿用 `Thin.full_range`。批数、共同记录以及所公开的最优策略分别有额外条件。定理 8 的新入口只处理有限随机带的有理概率。
- 引理 7 的公开视图、每个前缀的约束及查询计费，请连同第六版补充模块 `PaperExternalPublic` 中的 `Review.Scan.OpenRule.lemma7_public` 核查。程序能看到的历史由 `PublicView` 和 `PublicRule` 限定。
- 引理 22 需要先选样本量，再量化矩阵和抽样分布。上表入口只给出较弱的量词顺序。完整顺序由第六版补充模块 `PaperSample` 中的 `Review.lemma22_uniform` 给出，且显式指定 sampleSize。引理 23 的任意中心版本另见同文件的 `Review.lemma23_any_centers`。这些补充证明属于既有核验记录。
- 第六版的定理 20 只有七次幂，已从当前入口表换成 [Printed20](lean-add13/src/Printed20.lean)。主文第 9 节的最大分离比入口为 `Review.Manuscript.Printed.maximum_separation`，核对时还应读 `MaximumSeparation` 中上下确界、见证精度和两种输出任务的量词。

## 未编号结果

| 位置 | 中 / 英 | 覆盖范围 |
|---|---:|---|
| G.1 | 72 / 75 | 分数支配归约未纳入既有增补 |
| G.2 | 73 / 76 | [线性阈值](lean-add13/src/G2Threshold.lean) 的有理双收益查询模型。两种正松弛算法另需证明 |
| G.3 | 75 / 78 | 精确查询的置信度权衡未纳入既有增补 |
| G.4 | 77 / 80 | [单一目标轮](lean-add13/src/G4Result.lean) 的全域单侧界和两组匹配区间，见 [范围说明](lean-add13/README.md) |
| 9.3 | 36 / 37 | [最大比值的精度区间](lean-band/RatioBand.log) 已由 Lean 重新编译及回放 |
| G.3b | 76 / 79 | 失败概率与分离比的推论由纸面证明，沿用作者早稿的估值构造 |

G.3b 表示 G.3 的后半部分。表内页码指命题或段落的起始页。定理 1 的附加信息版本限定为构造中指定的最优行策略及其支撑行。第 9.3 节的正式声明是 `Review.Manuscript.Printed.ratio_band`，量词详见 [形式化范围](README.md)。配套卷的编号 25 至 37 只参加双语公式和引用检查。
