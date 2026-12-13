# Separating Value Estimation from Strategy Computation in Zero-Sum Matrix Games

[中文首页](README.zh-CN.md) · [一页导读](separation/overview-zh.pdf) · [Download v2.0](https://github.com/hhaa0716/zero-sum-matrix-games-query-rounds/releases/tag/v2.0) · [Reproduce the papers](separation/README.md) · [Theorem index](separation/proofs/index.md)

**How much more must you read to find a safe strategy than to estimate the value?** For fixed $0<s<1/2$, estimating the value takes a linear number of queries. A strategy must withstand every pure deviation. Finding one costs an extra factor of $\log\log n$, even with unrestricted adaptivity.

| Read the preprints | English | 中文 |
|:---|:---|:---|
| **Main paper** · Separation and uniform query bound | [PDF · 86 pages](separation/paper-en.pdf) | [主文 · 83 页](separation/paper-zh.pdf) |
| Companion · Value estimation at critical accuracy | [PDF · 94 pages](separation/companion-en.pdf) | [配套稿 · 87 页](separation/companion-zh.pdf) |

**Start on pages 2–5 of the main paper.** Page 3 gives Theorem 1 and Table 1. Page 9 links to the proofs. The main paper is self-contained.

## Main result

Each query reveals one entry of an unknown $n\times n$ matrix with rational payoffs in $[0,1]$. Computation is free. We count the worst-input expected number of distinct entries read and require success with probability at least $2/3$ on each input.

For fixed $0<s<1/2$, the optimal costs are

| Task | Required output | Queries |
|:---|:---|:---|
| Estimate the value | Absolute error at most $s/2$ | $\Theta_s(n)$ |
| Find strategies | Saddle-point gap at most $s$ | $\Theta_s(n\log\log n)$ |
| Do both | Both guarantees on the same run | $\Theta_s(n\log\log n)$ |

The strategy lower bound holds on a family of **binary games** even when the algorithm receives the exact value, a designated optimal row strategy and all its support rows for free, and only a safe column strategy is required.

For $0<s\le s_0<1/2$, the strategy and joint tasks share the uniform bound

$$
\Theta_{s_0}\left(\frac{n}{s^2}\log\left(1+\min\left\lbrace ns^2,s^{-2}\log n\right\rbrace\right)\right).
$$

- **Largest separation (§9.3).** The ratio has order $\log n$ at every $s=n^{-\alpha}$ with fixed $0<\alpha<1/2$. No accuracy gives a larger order.
- **Confidence (Appendix G.3).** At fixed $0<s<1/2$, reducing the allowed failure probability to $1/\log n$ makes both costs order $n\log\log n$.
- **Open problem (companion).** At $s=n^{-1/2}$, strategies require quadratic cost. Can one estimate the value of a general matrix with $o(n^2)$ queries?

## Check a result

| Goal | Start here |
|:---|:---|
| Follow a proof | [Sections and appendices](separation/source/README.md) · [Theorems and Lean statements](separation/proofs/index.md) |
| Rebuild the PDFs or run 80 finite checks | [Commands and downloads](separation/README.md) |
| Inspect the formal model or replay proofs | [Lean guide](separation/proofs/README.md) · Section 11 explains the limits of formal coverage |

## Versions and provenance

**[v2.0](separation/) is manuscript 14.** It incorporates and extends [Optimal Query Rounds for Zero-Sum Matrix Games (v1.1)](https://github.com/hhaa0716/zero-sum-matrix-games-query-rounds/releases/tag/v1.1). The top-level `paper/` and `proofs/` directories preserve that earlier work. See the [version guide](paper/README.md) for both editions.

The human contributor posed the questions and directed the investigation. OpenAI’s ChatGPT, including Codex agents, carried out most of the mathematical investigation, drafting, implementation and Lean formalization. Both volumes are unsigned preprints and include AI methodology statements.
