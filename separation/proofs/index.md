# Theorem index · Main paper

[中文索引](index.zh-CN.md) · [Main PDF](../paper-en.pdf) · [Section map](../source/README.md) · [Lean guide](README.md)

**Click a page number** to open the corresponding TeX source in that language. Each Lean link opens the printed statement and its axiom record. Some claims require several statements together. The tables use the PDF pagination of manuscript 14 (v2.0).

## Main results and methods

| # | Claim | EN | ZH | Lean statements |
|:---|:---|---:|---:|:---|
| 1 | Separation and the uniform bound | [3](../source/intro-en.tex#L61) | [3](../source/intro-zh.tex#L60) | [theoremOne](lean-add13/evidence/Claims.log#L22-L84) · [sameRun](notes/replay-v6/PaperMain.log#L8-L10) · [uniform](notes/replay-v6/PaperMain.log#L16-L26) |
| 2 | One-sided strategy lower bound | [10](../source/edge-en.tex#L13) | [10](../source/edge-zh.tex#L10) | [precise](lean-add13/evidence/Claims.log#L134-L144) |
| 3 | Value and fit for complementary rows | [10](../source/edge-en.tex#L48) | [10](../source/edge-zh.tex#L42) | [lemma3](lean-add13/evidence/Claims.log#L145-L154) |
| 4 | Mass outside small column sets | [11](../source/edge-en.tex#L122) | [11](../source/edge-zh.tex#L105) | [lemma4](lean-add13/evidence/Claims.log#L155-L168) |
| 5 | Stage simulation and interval regret | [13](../source/engine-en.tex#L36) | [13](../source/engine-zh.tex#L30) | [lemma5](lean-add13/evidence/Claims.log#L169-L190) · [finish](lean-add13/evidence/Claims.log#L191-L213) |
| 6 | Simultaneous screening | [15](../source/screen-en.tex#L3) | [15](../source/screen-zh.tex#L3) | [theorem6](lean-add13/evidence/Claims.log#L214-L225) · [vanishing](lean-add13/evidence/Claims.log#L226-L227) |
| 7 | Every prefix for designated labels | [15](../source/screen-en.tex#L39) | [15](../source/screen-zh.tex#L33) | [lemma7_open](lean-add13/evidence/Claims.log#L228-L254) · [bills](lean-add13/evidence/Claims.log#L255-L260) · [lemma7](lean-add13/evidence/Claims.log#L261-L275)<br>[fraction_zero](lean-add13/evidence/Claims.log#L276-L277) · [failure_zero](lean-add13/evidence/Claims.log#L278-L279)<br>[lemma7_public](notes/replay-v6/PaperExternalPublic.log#L16-L53) |
| 8 | Joint algorithm and rational tapes | [17](../source/critical-en.tex#L11) | [17](../source/critical-zh.tex#L9) | [Direct.theorem8](lean-add13/evidence/Claims.log#L280-L283)<br>[FiniteLaw.theorem8](lean-add13/evidence/Claims.log#L284-L289)<br>[feasible](lean-add13/evidence/Claims.log#L290-L291) · [works](lean-add13/evidence/Claims.log#L292-L300) · [dimensions](lean-add13/evidence/Claims.log#L301-L304) |
| 9 | Online comparison with a filtration | [18](../source/critical-en.tex#L26) | [17](../source/critical-zh.tex#L22) | [lemma9](lean-add13/evidence/Claims.log#L305-L311) · [lemma9_conditional](lean-add13/evidence/Claims.log#L312-L322) |
| 10 | Adaptive value lower bound | [20](../source/value-match-en.tex#L10) | [20](../source/value-match-zh.tex#L9) | [value_lower](lean-add13/evidence/Claims.log#L323-L332) · [paper_lower](lean-add13/evidence/Claims.log#L333-L344) |
| 11 | Value batches as accuracy varies | [23](../source/value-en.tex#L9) | [23](../source/value-zh.tex#L9) | [theorem11](lean-add13/evidence/Claims.log#L345-L362) |
| 12 | Designated sets and exceptions | [25](../source/value-en.tex#L170) | [25](../source/value-zh.tex#L144) | [rational12](lean-add13/evidence/Claims.log#L363-L371) |
| 13 | Fixed-accuracy budget tradeoff | [28](../source/rounds-en.tex#L10) | [27](../source/rounds-zh.tex#L9) | [Manuscript.theorem13](lean-add13/evidence/Claims.log#L372-L382)<br>[RoundBudget.theorem13](lean-add13/evidence/Claims.log#L383-L384) |
| 14 | Coarse-accuracy staircase | [37](../source/stairs-en.tex#L15) | [36](../source/stairs-zh.tex#L10) | [theorem14_complete](lean-add13/evidence/Claims.log#L385-L403) · [theorem14](lean-add13/evidence/Claims.log#L404-L405)<br>[theorem14_boundary](lean-add13/evidence/Claims.log#L406-L407) |
| 15 | Lower bound at a jump | [40](../source/stairs-en.tex#L185) | [39](../source/stairs-zh.tex#L157) | [critical](lean-add13/evidence/Claims.log#L408-L418) |

## Round tradeoffs

| # | Claim | EN | ZH | Lean statements |
|:---|:---|---:|---:|:---|
| A | Query exponent and rounds | [29](../source/trade-en.tex#L19) | [28](../source/trade-zh.tex#L16) | [theoremA](lean-add13/evidence/Claims.log#L85-L89) · [theoremA_balanced](lean-add13/evidence/Claims.log#L90-L107) |
| B | Narrow window for optimal rounds | [29](../source/trade-en.tex#L41) | [28](../source/trade-zh.tex#L32) | [theoremB](lean-add13/evidence/Claims.log#L108-L112) · [uniform_limit](lean-add13/evidence/Claims.log#L113-L117) |
| C | Uniform round bound for a fixed budget | [30](../source/trade-en.tex#L62) | [29](../source/trade-zh.tex#L47) | [Manuscript.theoremC](lean-add13/evidence/Claims.log#L118-L131)<br>[RoundBudget.theoremC](lean-add13/evidence/Claims.log#L132-L133) |

## Appendices A–F

| # | Claim | EN | ZH | Lean statements |
|:---|:---|---:|---:|:---|
| 16 | Batching the online algorithm | [42](../source/batch-en.tex#L3) | [42](../source/batch-zh.tex#L3) | [theorem16](lean-add13/evidence/Claims.log#L419-L430) · [appendixA](lean-add13/evidence/Claims.log#L431-L439) |
| 17 | Value upper bound for real payoffs | [46](../source/general-en.tex#L5) | [46](../source/general-zh.tex#L6) | [proposition17](lean-add13/evidence/Claims.log#L440-L442) |
| 18 | Uniform value lower bound | [48](../source/value-lb-en.tex#L6) | [48](../source/value-lb-zh.tex#L5) | [exceptional](lean-add13/evidence/Claims.log#L443-L447) · [stopping](lean-add13/evidence/Claims.log#L448-L451) |
| 19 | Convex hull for fixed-weight sampling | [51](../source/value-lb-en.tex#L113) | [50](../source/value-lb-zh.tex#L112) | [hull](lean-add13/evidence/Claims.log#L452-L454) |
| 20 | Value lower bound with a single log ratio | [52](../source/centered-en.tex#L11) | [51](../source/centered-zh.tex#L9) | [theorem20](lean-add13/evidence/Claims.log#L455-L464) |
| 21 | Online comparison lower bound | [59](../source/maxlower-en.tex#L8) | [58](../source/maxlower-zh.tex#L7) | [proposition21](lean-add13/evidence/Claims.log#L465-L474) |
| 22 | Sampling dominated vectors | [61](../source/curve-en.tex#L14) | [60](../source/curve-zh.tex#L15) | [lemma22_sampling](lean-add13/evidence/Claims.log#L475-L482)<br>[lemma22_uniform](notes/replay-v6/PaperSample.log#L1-L11) |
| 23 | Truncation on nested sets | [62](../source/curve-en.tex#L48) | [61](../source/curve-zh.tex#L47) | [lemma23_centers](lean-add13/evidence/Claims.log#L483-L495) · [lemma23](lean-add13/evidence/Claims.log#L496-L508)<br>[lemma23_any_centers](notes/replay-v6/PaperSample.log#L12-L22) |
| 24 | Deleting initial sample slots | [71](../source/endpoint-en.tex#L54) | [68](../source/endpoint-zh.tex#L52) | [lemma24_slots](lean-add13/evidence/Claims.log#L509-L533) · [lemma24](lean-add13/evidence/Claims.log#L534-L558) |

## Separation ratio and applications

| # | Claim | EN | ZH | Lean statements |
|:---|:---|---:|---:|:---|
| 9.3 | Largest ratio | [37](../source/ratio-en.tex#L2) | [36](../source/ratio-zh.tex#L2) | [maximum_separation](lean-add13/evidence/Claims.log#L680-L681) |
| 9.3 | Interval of witnesses | [37](../source/ratio-en.tex#L34) | [36](../source/ratio-zh.tex#L31) | [ratio_band](lean-band/RatioBand.log#L1-L19) |
| G.1 | Fractional domination | [75](../source/transfer-en.tex#L4) | [72](../source/transfer-zh.tex#L4) | Paper proof |
| G.2 | Rational bimatrix payoffs | [76](../source/transfer-en.tex#L118) | [73](../source/transfer-zh.tex#L93) | [threshold](lean-add13/evidence/Claims.log#L704-L709) |
| G.3 | Cost of confidence | [78](../source/transfer-en.tex#L254) | [75](../source/transfer-zh.tex#L193) | Paper proof |
| G.3 | Separation and confidence | [79](../source/transfer-en.tex#L331) | [76](../source/transfer-zh.tex#L251) | Paper proof |
| G.4 | Observed actions | [80](../source/online-en.tex#L2) | [77](../source/online-zh.tex#L2) | [polynomial](lean-add13/evidence/Claims.log#L815-L830) · [high_confidence](lean-add13/evidence/Claims.log#L831-L835) |

## What to check

- **Theorem 1.** The public strategy is a designated optimum. The joint task requires both guarantees on the same run. Read the uniform algorithm and its batch guarantee together.
- **Lemma 7.** Use [the public view](notes/semantic-lean/PaperExternalPublic.lean) to identify what an outside rule observes. The guarantee holds for each fixed rule.
- **Theorems 8 and 20.** The rational tape result gives no runtime bound. [Printed20](lean-add13/src/Printed20.lean) uses the current parameter split. The earlier seventh-power bound is weaker.
- **Lemmas 22–23.** In [PaperSample](notes/semantic-lean/PaperSample.lean), the sample size precedes the input and distribution. Use the arbitrary-centers version for Lemma 23.
- **Appendix G.** The two additional algorithms in G.2, the confidence comparison in G.3 and parts of G.4 rely on paper arguments. See [Section 11](../source/closing-en.tex#L2) and the [Lean guide](README.md) for the precise scope.

The [companion paper](../companion-en.pdf) contains items 25–37. They are outside this index and have no claim of full formal verification.
