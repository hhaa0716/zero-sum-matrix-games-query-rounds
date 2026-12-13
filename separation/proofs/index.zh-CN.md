# 主文命题与 Lean 陈述对照

[English index](index.md) · [中文主文](../paper-zh.pdf) · [双语目录](../source/README.md) · [Lean 复核指南](README.md)

**点击页码**可跳转到对应语言的 TeX 原文。点击 Lean 名称可查看完整形式陈述和所依赖的公理。同一行的多个声明可能需要合并使用。页码以第十四版（v2.0）PDF 为准。

## 主要结果与证明方法

| 编号 | 结论 | 中文 | EN | Lean 陈述 |
|:---|:---|---:|---:|:---|
| 1 | 查询分离和统一策略界 | [3](../source/intro-zh.tex#L60) | [3](../source/intro-en.tex#L61) | [theoremOne](lean-add13/evidence/Claims.log#L22-L84) · [sameRun](notes/replay-v6/PaperMain.log#L8-L10) · [uniform](notes/replay-v6/PaperMain.log#L16-L26) |
| 2 | 全精度单侧策略下界 | [10](../source/edge-zh.tex#L10) | [10](../source/edge-en.tex#L13) | [precise](lean-add13/evidence/Claims.log#L134-L144) |
| 3 | 互补行的值与拟合 | [10](../source/edge-zh.tex#L42) | [10](../source/edge-en.tex#L48) | [lemma3](lean-add13/evidence/Claims.log#L145-L154) |
| 4 | 列质量不能集中 | [11](../source/edge-zh.tex#L105) | [11](../source/edge-en.tex#L122) | [lemma4](lean-add13/evidence/Claims.log#L155-L168) |
| 5 | 逐阶段模拟和区间后悔 | [13](../source/engine-zh.tex#L30) | [13](../source/engine-en.tex#L36) | [lemma5](lean-add13/evidence/Claims.log#L169-L190) · [finish](lean-add13/evidence/Claims.log#L191-L213) |
| 6 | 联合筛查上界 | [15](../source/screen-zh.tex#L3) | [15](../source/screen-en.tex#L3) | [theorem6](lean-add13/evidence/Claims.log#L214-L225) · [vanishing](lean-add13/evidence/Claims.log#L226-L227) |
| 7 | 指定标签的逐前缀保证 | [15](../source/screen-zh.tex#L33) | [15](../source/screen-en.tex#L39) | [lemma7_open](lean-add13/evidence/Claims.log#L228-L254) · [bills](lean-add13/evidence/Claims.log#L255-L260) · [lemma7](lean-add13/evidence/Claims.log#L261-L275) · [fraction_zero](lean-add13/evidence/Claims.log#L276-L277) · [failure_zero](lean-add13/evidence/Claims.log#L278-L279) · [lemma7_public](notes/replay-v6/PaperExternalPublic.log#L16-L53) |
| 8 | 直接联合算法与有理随机带 | [17](../source/critical-zh.tex#L9) | [17](../source/critical-en.tex#L11) | [Direct.theorem8](lean-add13/evidence/Claims.log#L280-L283) · [FiniteLaw.theorem8](lean-add13/evidence/Claims.log#L284-L289) · [feasible](lean-add13/evidence/Claims.log#L290-L291) · [works](lean-add13/evidence/Claims.log#L292-L300) · [dimensions](lean-add13/evidence/Claims.log#L301-L304) |
| 9 | 在线比较与一般滤过 | [17](../source/critical-zh.tex#L22) | [18](../source/critical-en.tex#L26) | [lemma9](lean-add13/evidence/Claims.log#L305-L311) · [lemma9_conditional](lean-add13/evidence/Claims.log#L312-L322) |
| 10 | 自适应估值下界 | [20](../source/value-match-zh.tex#L9) | [20](../source/value-match-en.tex#L10) | [value_lower](lean-add13/evidence/Claims.log#L323-L332) · [paper_lower](lean-add13/evidence/Claims.log#L333-L344) |
| 11 | 变精度估值的批数 | [23](../source/value-zh.tex#L9) | [23](../source/value-en.tex#L9) | [theorem11](lean-add13/evidence/Claims.log#L345-L362) |
| 12 | 指定集合与少量例外 | [25](../source/value-zh.tex#L144) | [25](../source/value-en.tex#L170) | [rational12](lean-add13/evidence/Claims.log#L363-L371) |
| 13 | 固定精度的预算权衡 | [27](../source/rounds-zh.tex#L9) | [28](../source/rounds-en.tex#L10) | [Manuscript.theorem13](lean-add13/evidence/Claims.log#L372-L382) · [RoundBudget.theorem13](lean-add13/evidence/Claims.log#L383-L384) |
| 14 | 粗精度阶梯 | [36](../source/stairs-zh.tex#L10) | [37](../source/stairs-en.tex#L15) | [theorem14_complete](lean-add13/evidence/Claims.log#L385-L403) · [theorem14](lean-add13/evidence/Claims.log#L404-L405) · [theorem14_boundary](lean-add13/evidence/Claims.log#L406-L407) |
| 15 | 跳点下界 | [39](../source/stairs-zh.tex#L157) | [40](../source/stairs-en.tex#L185) | [critical](lean-add13/evidence/Claims.log#L408-L418) |

## 查询预算与自适应轮数

| 编号 | 结论 | 中文 | EN | Lean 陈述 |
|:---|:---|---:|---:|:---|
| A | 查询指数与自适应轮数 | [28](../source/trade-zh.tex#L16) | [29](../source/trade-en.tex#L19) | [theoremA](lean-add13/evidence/Claims.log#L85-L89) · [theoremA_balanced](lean-add13/evidence/Claims.log#L90-L107) |
| B | 最优轮数的窄区间 | [28](../source/trade-zh.tex#L32) | [29](../source/trade-en.tex#L41) | [theoremB](lean-add13/evidence/Claims.log#L108-L112) · [uniform_limit](lean-add13/evidence/Claims.log#L113-L117) |
| C | 指定预算下的统一轮数界 | [29](../source/trade-zh.tex#L47) | [30](../source/trade-en.tex#L62) | [Manuscript.theoremC](lean-add13/evidence/Claims.log#L118-L131) · [RoundBudget.theoremC](lean-add13/evidence/Claims.log#L132-L133) |

## 附录 A 至 F

| 编号 | 结论 | 中文 | EN | Lean 陈述 |
|:---|:---|---:|---:|:---|
| 16 | 附录 A 的批处理 | [42](../source/batch-zh.tex#L3) | [42](../source/batch-en.tex#L3) | [theorem16](lean-add13/evidence/Claims.log#L419-L430) · [appendixA](lean-add13/evidence/Claims.log#L431-L439) |
| 17 | 实数矩阵的估值上界 | [46](../source/general-zh.tex#L6) | [46](../source/general-en.tex#L5) | [proposition17](lean-add13/evidence/Claims.log#L440-L442) |
| 18 | 估值的统一下界 | [48](../source/value-lb-zh.tex#L5) | [48](../source/value-lb-en.tex#L6) | [exceptional](lean-add13/evidence/Claims.log#L443-L447) · [stopping](lean-add13/evidence/Claims.log#L448-L451) |
| 19 | 固定重量抽样的凸包 | [50](../source/value-lb-zh.tex#L112) | [51](../source/value-lb-en.tex#L113) | [hull](lean-add13/evidence/Claims.log#L452-L454) |
| 20 | 一次对数比的估值下界 | [51](../source/centered-zh.tex#L9) | [52](../source/centered-en.tex#L11) | [theorem20](lean-add13/evidence/Claims.log#L455-L464) |
| 21 | 在线比较下界 | [58](../source/maxlower-zh.tex#L7) | [59](../source/maxlower-en.tex#L8) | [proposition21](lean-add13/evidence/Claims.log#L465-L474) |
| 22 | 受支配向量的抽样表示 | [60](../source/curve-zh.tex#L15) | [61](../source/curve-en.tex#L14) | [lemma22_sampling](lean-add13/evidence/Claims.log#L475-L482) · [lemma22_uniform](notes/replay-v6/PaperSample.log#L1-L11) |
| 23 | 嵌套集合的累计截断 | [61](../source/curve-zh.tex#L47) | [62](../source/curve-en.tex#L48) | [lemma23_centers](lean-add13/evidence/Claims.log#L483-L495) · [lemma23](lean-add13/evidence/Claims.log#L496-L508) · [lemma23_any_centers](notes/replay-v6/PaperSample.log#L12-L22) |
| 24 | 初始抽样槽的删除重放 | [68](../source/endpoint-zh.tex#L52) | [71](../source/endpoint-en.tex#L54) | [lemma24_slots](lean-add13/evidence/Claims.log#L509-L533) · [lemma24](lean-add13/evidence/Claims.log#L534-L558) |

## 分离比与应用

| 编号 | 结论 | 中文 | EN | Lean 陈述 |
|:---|:---|---:|---:|:---|
| 9.3 | 最大分离比 | [36](../source/ratio-zh.tex#L2) | [37](../source/ratio-en.tex#L2) | [maximum_separation](lean-add13/evidence/Claims.log#L680-L681) |
| 9.3 | 达到最大量级的精度区间 | [36](../source/ratio-zh.tex#L31) | [37](../source/ratio-en.tex#L34) | [ratio_band](lean-band/RatioBand.log#L1-L19) |
| G.1 | 分数支配归约 | [72](../source/transfer-zh.tex#L4) | [75](../source/transfer-en.tex#L4) | 纸面证明 |
| G.2 | 有理双矩阵收益的线性阈值 | [73](../source/transfer-zh.tex#L93) | [76](../source/transfer-en.tex#L118) | [threshold](lean-add13/evidence/Claims.log#L704-L709) |
| G.3 | 提高置信度的查询代价 | [75](../source/transfer-zh.tex#L193) | [78](../source/transfer-en.tex#L254) | 纸面证明 |
| G.3 | 置信度与分离比 | [76](../source/transfer-zh.tex#L251) | [79](../source/transfer-en.tex#L331) | 纸面证明 |
| G.4 | 可观测行动下的两组匹配界 | [77](../source/online-zh.tex#L2) | [80](../source/online-en.tex#L2) | [polynomial](lean-add13/evidence/Claims.log#L815-L830) · [high_confidence](lean-add13/evidence/Claims.log#L831-L835) |

## 核对时需要保留的条件

- **定理 1** 公开的是构造中指定的最优行策略。联合输出需在同一次运行中同时成功。查询上界与批数保证需一起核对。
- **引理 7** 的外接规则只能看到[指定的公开信息](notes/semantic-lean/PaperExternalPublic.lean)及自身记录。概率保证对每条预先固定的规则分别成立。
- **定理 8 与 20** 的核查要分开。有理随机带的存在性不保证运行时间。定理 20 使用 [Printed20](lean-add13/src/Printed20.lean) 的新版分区证明，早期七次幂结论较弱。
- **引理 22、23** 需对照 [PaperSample](notes/semantic-lean/PaperSample.lean)。引理 22 先选样本量，再量化矩阵和抽样分布。引理 23 使用任意中心版本。
- **附录 G** 中，G.2 的两种附加算法、G.3 的置信度权衡、G.4 的部分范围仍依靠纸面论证。详见[主文第 11 节](../source/closing-zh.tex#L2)和 [Lean 指南](README.md)。

[配套稿](../companion-zh.pdf)的编号为 25 至 37，不在本索引的形式核验范围内。
