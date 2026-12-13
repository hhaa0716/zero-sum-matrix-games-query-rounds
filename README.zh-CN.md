# 零和矩阵博弈中估值与求策略的查询复杂度分离

[中文论文](separation/paper-zh.pdf) · [English paper](separation/paper-en.pdf) · [一页导读](separation/overview-zh.pdf) · [英文项目说明](README.md) · [Lean 命题对照](separation/proofs/index.zh-CN.md) · [下载 v2.0](https://github.com/hhaa0716/zero-sum-matrix-games-query-rounds/releases/tag/v2.0)

**已经知道精确的博弈值，还要读多少条目才能找到安全策略？** 对一族二元矩阵，即使再公开一个指定的最优行策略及其支撑上的全部行，只求能抵御所有纯行的列策略，所需查询仍比在一般有理矩阵上从头估值更多。

本次发布为第十四版中英文预印本，仓库标签为 v2.0。主文第 2 至 5 页说明研究问题和证明思路，第 3 页给出定理 1 与表 1，第 9 页可跳转至各项证明。

## 主要结论

收益矩阵为 $n\times n$，条目是 $[0,1]$ 中的有理数。每次查询精确读取一个条目，允许逐次自适应，计算免费。每个输入上的成功概率至少为 $2/3$，代价按最坏输入下读取的不同条目数的期望计算。

固定 $0<s<1/2$，两类任务有严格分离。

| 输出 | 保证 | 最优查询量 |
|---|---|---|
| 估值 | 绝对误差至多 $s/2$ | $\Theta_s(n)$ |
| 策略对 | 鞍点间隙至多 $s$ | $\Theta_s(n\log\log n)$ |
| 联合输出 | 同一次运行中同时满足两项保证 | $\Theta_s(n\log\log n)$ |

在 $0<s\le s_0<1/2$ 上，求策略和联合输出的统一查询界均为

$$
\Theta_{s_0}\left(\frac{n}{s^2}\log\left(1+\min\left\lbrace ns^2,s^{-2}\log n\right\rbrace\right)\right).
$$

- **分离能有多大？** 第 9.3 节证明最大比值为对数阶。对每个固定的 $0<\alpha<1/2$，精度 $s=n^{-\alpha}$ 都达到这一量级。
- **分离何时消失？** 附录 G.3 说明，固定 $0<s<1/2$，将容许失败概率降到 $1/\log n$，估值与求策略的查询量就都达到 $\Theta_s(n\log\log n)$。
- **临界精度是否能节省查询？** 在 $s=n^{-1/2}$ 处，求策略需要二次查询量。一般矩阵估值能否做到 $o(n^2)$ 仍然开放。[中文配套稿](separation/companion-zh.pdf)和[英文配套稿](separation/companion-en.pdf)单独研究这个问题，主文结论不依赖配套稿。

## 复核与历史版本

[源码与复现说明](separation/README.md)提供双语排版和 80 项有限测试的运行方法。形式化范围见主文第 11 节、[Lean 复核指南](separation/proofs/README.md)及[中英文页码与声明对照](separation/proofs/index.zh-CN.md)。部分应用与配套稿仍依靠纸面证明。

新版整合并扩展了[早期查询轮数论文 v1.1](https://github.com/hhaa0716/zero-sum-matrix-games-query-rounds/tree/v1.1)。当前文件位于 [separation](separation/) 目录，原有的 [paper](paper/) 和 [proofs](proofs/) 目录保留早期工作。

研究问题及方向由人类贡献者提出。数学推导、论文起草、程序实现与 Lean 形式化的大部分工作由 OpenAI 的 ChatGPT（包括 Codex 智能体）完成。两种语言的论文均以未署名预印本形式发布。两卷末尾均说明了 AI 的使用情况。
