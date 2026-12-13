# Source map · 中英文论文源码

[Reproduce / 编译与测试](../README.md) · [Theorem index](../proofs/index.md) · [命题索引](../proofs/index.zh-CN.md)

Select a topic to open its English or Chinese TeX source. The page numbers refer to the v2.0 PDFs. 请选择对应语言的章节标题跳转到源码。页码以第十四版 PDF 为准。

| Volume | English | 中文 |
|:---|:---|:---|
| Main paper · §§1–11, A–G | [PDF](../paper-en.pdf) · [Master file](paper-en.tex) · [Proof guide](guideindex-en.tex) | [主文](../paper-zh.pdf) · [主文件](paper-zh.tex) · [证明目录](guideindex-zh.tex) |
| Companion · H–R | [PDF](../companion-en.pdf) · [Master file](companion-en.tex) · [Guide](compguide-en.tex) | [配套稿](../companion-zh.pdf) · [主文件](companion-zh.tex) · [目录](compguide-zh.tex) |
| Chinese overview | [One-page summary](../overview-zh.pdf) | [导读源码](../guide.tex) |

## Main paper · 主文

| § | English · page | 中文 · 页码 |
|:---|:---|:---|
| 1 | [The two tasks, Theorem 1 and Table 1](intro-en.tex#L23) · 2 | [两种输出、定理 1 与表 1](intro-zh.tex#L22) · 2 |
| 2 | [Why every small set of columns misses probability mass](edge-en.tex#L2) · 10 | [小列集之外的概率质量与策略下界](edge-zh.tex#L2) · 10 |
| 3 | [Building a strategy on a growing set of actions](engine-en.tex#L1) · 12 | [逐步扩大行动集合](engine-zh.tex#L1) · 12 |
| 4 | [Screening many actions with one sample](screen-en.tex#L1) · 15 | [用共享样本同时检验多个行动](screen-zh.tex#L1) · 15 |
| 5 | [High accuracy via two restricted games](critical-en.tex#L1) · 17 | [用两个受限博弈达到高精度](critical-zh.tex#L1) · 17 |
| 6 | [Value lower bound by adaptive moment matching](value-match-en.tex#L1) · 20 | [通过自适应矩匹配证明估值下界](value-match-zh.tex#L1) · 20 |
| 7 | [Estimating the value from cumulative gains](value-en.tex#L1) · 23 | [利用累计增益估计博弈值](value-zh.tex#L2) · 23 |
| 8 | [Query budgets and adaptive batches](rounds-en.tex#L2) · 28 | [查询预算与自适应批数](rounds-zh.tex#L2) · 27 |
| 8.1 | [Round theorems A–C](trade-en.tex#L1) · 29 | [轮数定理 A 至 C](trade-zh.tex#L2) · 28 |
| 8.2 | [Budget and accuracy tradeoff](frontier-en.tex#L2) · 30 | [预算与精度的权衡](frontier-zh.tex#L2) · 29 |
| 9 | [Proof of Theorem 1 and the lower bound with public information](unify-en.tex#L2) · 34 | [定理 1 的证明与公开信息下的策略下界](unify-zh.tex#L2) · 33 |
| 9.2 | [Round lower bound with public information](public-en.tex#L1) · 36 | [公开信息下的轮数下界](public-zh.tex#L2) · 35 |
| 9.3 | [Maximum ratio and the interval of witnesses](ratio-en.tex#L2) · 37 | [最大分离比与精度区间](ratio-zh.tex#L2) · 36 |
| 10 | [The iterated logarithms at coarse accuracy](stairs-en.tex#L3) · 37 | [粗精度区间的迭代对数阶梯](stairs-zh.tex#L1) · 36 |
| 11 | [What remains open and what Lean covers](closing-en.tex#L2) · 41 | [开放问题与 Lean 核验范围](closing-zh.tex#L2) · 41 |

## Main appendices · 主文附录

| § | English · page | 中文 · 页码 |
|:---|:---|:---|
| A | [Batching the high-accuracy algorithm](batch-en.tex#L1) · 42 | [高精度算法的分批实现](batch-zh.tex#L1) · 42 |
| B | [Value upper bound from fixed comparators](general-en.tex#L1) · 46 | [固定比较策略给出的估值上界](general-zh.tex#L1) · 46 |
| C | [Uniform lower bound for the value](value-lb-en.tex#L2) · 48 | [全精度估值下界](value-lb-zh.tex#L1) · 47 |
| C.3 | [Value lower bound in Theorem 20](centered-en.tex#L2) · 52 | [定理 20 的估值下界](centered-zh.tex#L2) · 51 |
| D | [The online comparison used in the high-accuracy algorithm](apps-en.tex#L1) · 58 | [高精度算法中的在线比较问题](apps-zh.tex#L3) · 58 |
| D.1 | [Lower bound for online comparison](maxlower-en.tex#L1) · 58 | [在线比较下界](maxlower-zh.tex#L1) · 58 |
| E | [Query exponents and the hidden-word problem](curve-en.tex#L1) · 61 | [查询指数与隐藏字串问题](curve-zh.tex#L2) · 60 |
| F | [The near-linear budget and the full adaptive transcript](endpoint-en.tex#L1) · 69 | [近线性预算与完整自适应查询记录](endpoint-zh.tex#L2) · 67 |
| G | [Graph queries, bimatrix games and confidence](transfer-en.tex#L1) · 75 | [图查询、双矩阵博弈与置信度](transfer-zh.tex#L1) · 72 |
| G.4 | [Playing an accurate pair with noisy feedback](online-en.tex#L2) · 80 | [带噪反馈下实际使用的策略](online-zh.tex#L2) · 77 |

## Companion · 配套稿

| § | English · page | 中文 · 页码 |
|:---|:---|:---|
| H | [Hidden Gaussian directions and growing chains](shifted-en.tex#L1) · 3 | [隐藏高斯方向与增长链](shifted-zh.tex#L1) · 3 |
| I | [Limits of choosing addresses from a short list](nested-en.tex#L1) · 26 | [查询地址受预设集合限制时的下界](nested-zh.tex#L1) · 24 |
| J | [Two restrictions that preserve the value](profile-en.tex#L1) · 30 | [两种保持博弈值的限制](profile-zh.tex#L1) · 28 |
| K | [Average violations and public defenses](witness-en.tex#L1) · 33 | [平均违反量与公开的防守策略](witness-zh.tex#L1) · 31 |
| L | [Third-order estimates and the hidden-row reduction](extended-en.tex#L1) · 40 | [三阶估计与隐藏行归约](extended-zh.tex#L1) · 37 |
| M | [Nearly uniform equilibria and sampling the interaction](flat-en.tex#L1) · 50 | [近均匀均衡与相互作用的抽样估计](flat-zh.tex#L1) · 46 |
| N | [Value estimation under near indifference](equalizer-en.tex#L1) · 58 | [纯行动收益接近相等时的估值](equalizer-zh.tex#L1) · 53 |
| O | [Two observations per middle entry and the sharper lower bound](coherent-en.tex#L1) · 61 | [双通道观测与加强的估值下界](coherent-zh.tex#L1) · 56 |
| P | [An equilibrium promise versus explicit probability caps](nearly-en.tex#L1) · 75 | [均衡性质承诺与显式概率上限](nearly-zh.tex#L1) · 69 |
| Q | [Concentration on one side and the sharp pure-row bound](support-en.tex#L1) · 87 | [单侧集中与存在纯最优行时的紧界](support-zh.tex#L1) · 80 |
| R | [Exact values and complete equilibrium sets](saddle-en.tex#L2) · 92 | [精确估值与全部均衡的恢复](saddle-zh.tex#L2) · 85 |

[Build script](build.py) · [Layout](layout.tex) · [Main references](references.tex) · [Companion references](comprefs.tex) · [Cross-volume labels](mainlinks.tex)
