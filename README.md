# Separating Value Estimation from Strategy Computation in Zero-Sum Matrix Games

[English paper](separation/paper-en.pdf) · [中文论文](separation/paper-zh.pdf) · [中文导读](separation/overview-zh.pdf) · [中文项目说明](README.zh-CN.md) · [Lean guide](separation/proofs/README.md) · [Release v2.0](https://github.com/hhaa0716/zero-sum-matrix-games-query-rounds/releases/tag/v2.0)

**How much more information does a safe strategy require than the value of a game?** Suppose the value, one optimal row strategy and all rows in its support are available for free. Even then, on a family of binary games, finding a column strategy safe against every row requires more queries than estimating the value from scratch on arbitrary rational games.

This repository contains the bilingual preprint, its companion on critical accuracy, the TeX sources, finite checks and Lean developments. The PDFs carry manuscript version 14. The release tag is v2.0.

## The separation

The row player maximizes and the column player minimizes the payoff on an unknown $n\times n$ matrix with rational entries in $[0,1]$. Each query reveals one entry exactly. Algorithms may adapt after every query. We minimize the worst-input expected number of distinct addresses read, with success probability at least $2/3$ per input. Computation is free.

For any fixed $0<s<1/2$, the optimal costs are

| Output | Required guarantee | Queries |
|---|---|---|
| Value estimate $z$ | Absolute error at most $s/2$ | $\Theta_s(n)$ |
| Mixed strategies $(x,y)$ | $\max_i(Ay)_i-\min_j(x^\top A)_j\le s$ | $\Theta_s(n\log\log n)$ |
| Both on the same run | Both guarantees hold together | $\Theta_s(n\log\log n)$ |

Uniformly for $0<s\le s_0<1/2$, the strategy and joint costs are both of order

$$
\Theta_{s_0}\left(\frac{n}{s^2}\log\left(1+\min\left\lbrace ns^2,s^{-2}\log n\right\rbrace\right)\right).
$$

The largest strategy-to-value cost ratio over $0<s<1$ has order $\log n$. Every fixed polynomial tolerance $s=n^{-\alpha}$ with $0<\alpha<1/2$ attains that order. Confidence matters too. At fixed $0<s<1/2$, reducing the allowed failure probability to $1/\log n$ makes both costs order $n\log\log n$.

## Reading and reproduction

- **Main paper.** Start with pages 2–5. Theorem 1 and Table 1 are on page 3, the proof guide on page 9. Sections 2 and 9.1 prove the lower bound with public information. Section 9.3 bounds the largest separation. Appendix G.3 studies confidence.
- **Critical accuracy.** [English companion](separation/companion-en.pdf) · [中文配套稿](separation/companion-zh.pdf). At $s=n^{-1/2}$, strategies require quadratic cost. Whether the value of a general matrix can be estimated with $o(n^2)$ queries remains open. The main results are independent of this companion.
- **Reproduce the paper.** The [source and check instructions](separation/README.md) cover the four PDFs, the one-page overview and the 80 finite tests. The [release](https://github.com/hhaa0716/zero-sum-matrix-games-query-rounds/releases/tag/v2.0) includes standalone downloads and SHA-256 digests.
- **Check the mathematical scope.** See Section 11 and the [Lean guide](separation/proofs/README.md). Useful starting points include [the main theorem](separation/proofs/baseline/src/M5TheoremOne.lean), [the current value lower bound](separation/proofs/lean-add13/src/Printed20.lean) and [the interval of witnesses](separation/proofs/lean-band/RatioBand.lean). Some applications and the companion remain paper proofs.

## Earlier work and research provenance

The paper incorporates and extends [Optimal Query Rounds for Zero-Sum Matrix Games, v1.1](https://github.com/hhaa0716/zero-sum-matrix-games-query-rounds/tree/v1.1). The original [paper](paper/) and [proofs](proofs/) directories retain the earlier query-rounds work. The current files are in [separation](separation/).

The human contributor posed the questions and directed the investigation. OpenAI’s ChatGPT, including Codex agents, carried out most of the mathematical investigation, drafting, implementation, and Lean formalization. The manuscripts are distributed without an author byline as preprints. See the AI methodology statements in both volumes.
