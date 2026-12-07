# Optimal Query Rounds for Zero-Sum Matrix Games

*The tradeoff between entry queries and adaptive rounds*

[Read the English paper](paper/en/paper.pdf) · [中文论文](paper/zh/paper.pdf) · [中文导读](README.zh-CN.md) · [Lean proof guide](proofs/README.md) · [Download the v1.1 release](https://github.com/hhaa0716/zero-sum-matrix-games-query-rounds/releases/tag/v1.1)

When can reading more payoff entries in parallel reduce the number of times a solver must wait for answers? For fixed accuracy, the paper determines the optimal round count up to constant factors across the full range of subquadratic query exponents. At the near-linear end it identifies the leading constant. Even estimating the value alone on binary games incurs the same round order as finding both players’ strategies and the value on rational games.

The bilingual preprint is titled *Optimal Query Rounds for Zero-Sum Matrix Games*. The first six pages present the main results. The proofs start on page 7.

## What the bounds say

The unknown input is an $n\times n$ rational payoff matrix with entries in $[0,1]$. In each round, the algorithm fixes every address before seeing any of that round’s answers. Each distinct entry costs one query. Computation between rounds is unrestricted. At accuracy $s$, the joint task requires both a value estimate within $s/2$ and strategies with full saddle-point gap at most $s$, on the same run with probability at least $2/3$ on each input.

At fixed accuracy $0<s<1$ and exponent $0\le a<1$, allow $n^{1+a+o(1)}$ worst-input expected queries as $n$ grows. For value estimation alone, strategies alone, and the joint task, the optimal number of rounds is $\Theta(1/\sqrt{s\max\{a,s\}})$, with absolute constants. For $a>s$ the count is $\Theta(1/\sqrt{as})$. Along parameter pairs with $s$ tending to zero, the gain over $1/s$ grows without bound only if $a/s$ tends to infinity, taking $n$ large at each pair. In this regime of $a>s$, the algorithm uses two sampling scales. A matching binary construction hides successive words whose length limits what can be learned in advance. [Proof of the budget curve](paper/en/frontier.tex)

| Result | Payoff queries | Adaptive rounds |
| --- | --- | --- |
| Joint upper bound at the classical budget | $O_\gamma(ns^{-2}\log(2n))$ | At most $2\lceil(1+\gamma)/s\rceil+1$ |
| Joint upper bound within five rounds of the lower bound | $O(ns^{-4}\log(2n))$ | At most $2\lceil1/s\rceil+3$ |
| Lower bound for estimating the value alone on binary matrices | $n^{1+o(1)}$ | At least $2\lceil1/s\rceil-2$ |

Both upper bounds hold on every random tape as query and round budgets, for $0<s\le1$. In the first row, fix $0<\gamma\le1$ in advance. The third row allows worst-input **expected** query cost and applies at fixed $0<s<1/4$ as the dimension grows. Its bound follows from the companion low-rank manuscript, reference [14] in the paper, and the proof is reproduced in Appendix A.6.2. The five-round comparison pairs the **second and third** rows. For example, at $s=0.01$, the optimal number of rounds for value estimation is between 201 and 203 under a fixed-accuracy $O_s(n\log(2n))$ budget.

The algorithm uses the same sample to choose strategies and decide what to read. The proof shows which sample points can be removed while reproducing those choices, and uses this to bound the area of the queried rectangle. This accounts for the cost of adaptive selection. [Proof of the single-logarithm bound](paper/en/cumulative_specialists.tex)

At improving accuracy $s=1/\ln n$, a full tradeoff is proved on an interval of budgets. At the strict $O(n\ln^3 n)$ budget, the optimal round count for **unrestricted binary value estimation** remains between $\Omega(\ln n/\sqrt{\ln\ln n})$ and $O(\ln n)$. The paper identifies structural promises under which matching bounds are possible.

## Reproduce and inspect

- **Typeset either edition.** With Python 3 and XeLaTeX installed, run `python paper/en/build.py` or `python paper/zh/build.py` from the repository root. The script writes `build/paper.pdf` inside that edition’s directory. The published PDFs are the reviewed desktop editions.
- **Check the formal statements.** Start with [the proof guide](proofs/README.md) and [the statement-to-evidence index](proofs/proofs-delivery/evidence/registry.md). The declarations for the [two query budgets](proofs/proofs-delivery/extensions/SingleLog/SingleLog/ScannerMain.lean), the [five-round window](proofs/proofs-delivery/extensions/TightWindowLean/TightWholeWindow.lean), and the [variable-budget curve](proofs/proofs-delivery/extensions/CurveLean/CurveBudgetOptimalMain.lean) can be read directly on GitHub. Appendix D gives the scope of formal verification. Some appendix arguments remain paper proofs.
- **Download a versioned copy.** The [v1.1 release](https://github.com/hhaa0716/zero-sum-matrix-games-query-rounds/releases/tag/v1.1) includes the revised PDFs, the Lean bundle, the supplementary computations, and checksums. The [v1.0 archive](https://github.com/hhaa0716/zero-sum-matrix-games-query-rounds/releases/tag/v1.0) preserves the original typesetting.

## Research provenance

The human contributor posed the questions and directed the investigation. OpenAI’s ChatGPT, including Codex agents, carried out most of the mathematical investigation, drafting, implementation, and Lean formalization. The manuscripts are distributed without an author byline as preprints.
