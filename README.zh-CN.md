# 零和矩阵博弈中估值与求策略的查询复杂度分离

[English](README.md) · [一页导读](separation/overview-zh.pdf) · [下载 v2.0](https://github.com/hhaa0716/zero-sum-matrix-games-query-rounds/releases/tag/v2.0) · [编译与测试](separation/README.md) · [命题与 Lean 对照](separation/proofs/index.zh-CN.md)

**找到一条安全策略，比估算博弈值要多读多少个条目？** 固定 $0<s<1/2$ 时，估值的查询量随矩阵维数线性增长。策略要同时抵御所有纯行动的偏离。即使允许逐次自适应查询，求策略与估值的查询量之比仍达到 $\log\log n$ 量级。

| 阅读预印本 | 中文 | English |
|:---|:---|:---|
| **主文** · 复杂度分离与统一查询界 | [中文主文 · 83 页](separation/paper-zh.pdf) | [Main paper · 86 pp.](separation/paper-en.pdf) |
| 配套稿 · 临界精度下的估值 | [中文配套稿 · 87 页](separation/companion-zh.pdf) | [Companion · 94 pp.](separation/companion-en.pdf) |

**建议先看主文第 2 至 5 页。** 第 3 页是定理 1 和表 1，第 9 页可跳转到各项证明。主文结论不依赖配套稿。

## 主要结论

收益矩阵为 $n\times n$，条目是 $[0,1]$ 中的有理数。每次查询精确读取一个条目，计算免费。要求每个输入上的成功概率至少为 $2/3$，按最坏输入下读取的不同条目数的期望计费。

固定 $0<s<1/2$，三种任务的最优查询量如下。

| 任务 | 输出要求 | 最优查询量 |
|:---|:---|:---|
| 估值 | 绝对误差至多 $s/2$ | $\Theta_s(n)$ |
| 求策略 | 鞍点间隙至多 $s$ | $\Theta_s(n\log\log n)$ |
| 联合输出 | 同一次运行中满足两项要求 | $\Theta_s(n\log\log n)$ |

即使在一族**二元矩阵**上，免费给出精确博弈值、一个指定的最优行策略及其支撑上的全部行，且只要求输出安全的列策略，求策略的下界仍成立。

当 $0<s\le s_0<1/2$ 时，求策略和联合输出有相同的统一查询界

$$
\Theta_{s_0}\left(\frac{n}{s^2}\log\left(1+\min\left\lbrace ns^2,s^{-2}\log n\right\rbrace\right)\right).
$$

- **分离最多有多大？** 第 9.3 节证明最大比值为对数阶。对每个固定的 $0<\alpha<1/2$，精度 $s=n^{-\alpha}$ 都达到这一量级。
- **提高置信度会怎样？** 附录 G.3 证明，固定 $0<s<1/2$，将容许失败概率降至 $1/\log n$，估值与求策略的查询量就都达到 $\Theta_s(n\log\log n)$。
- **临界精度能否节省查询？** 当 $s=n^{-1/2}$ 时，求策略需要二次查询量。一般矩阵估值能否做到 $o(n^2)$ 仍然开放，配套稿专门研究这个问题。

## 复核路径

| 目的 | 建议入口 |
|:---|:---|
| 找一条定理的证明 | [双语章节目录](separation/source/README.md) · [命题、页码与 Lean 陈述](separation/proofs/index.zh-CN.md) |
| 重新编译论文或运行 80 项有限测试 | [下载与复现步骤](separation/README.md) |
| 核对形式模型或重建 Lean 证明 | [Lean 复核指南](separation/proofs/README.md) · 主文第 11 节说明核验边界 |

## 版本与研究说明

**[当前版 v2.0](separation/) 对应论文第十四版**，整合并扩展了[早期查询轮数论文 v1.1](https://github.com/hhaa0716/zero-sum-matrix-games-query-rounds/releases/tag/v1.1)。根目录的 `paper/` 和 `proofs/` 保留早期成果。[版本对照](paper/README.md)列出两版的论文和证明入口。

研究问题及方向由人类贡献者提出。数学推导、论文起草、程序实现与 Lean 形式化的大部分工作由 OpenAI 的 ChatGPT（包括 Codex 智能体）完成。两卷均以未署名预印本形式发布，文末说明 AI 的使用情况。
