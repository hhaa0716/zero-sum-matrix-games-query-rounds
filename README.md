# Near-Optimal Query Rounds for Zero-Sum Matrix Games at the Classical Payoff-Query Budget

[Read the English paper](paper/en/paper.pdf) · [中文论文](paper/zh/paper.pdf) · [中文导读](README.zh-CN.md) · [Lean proof guide](proofs/README.md) · [Download the release](https://github.com/hhaa0716/zero-sum-matrix-games-query-rounds/releases/tag/v1.0)

How often must an algorithm wait for answers before choosing its next queries? In a zero-sum matrix game, it can estimate the value and find near-optimal strategies for both players using the classical number of payoff queries, in a number of rounds independent of the matrix size at each fixed accuracy. Even estimating the value of a binary matrix forces nearly as many rounds.

The bilingual preprint is titled *Optimal Query Rounds for Zero-Sum Matrix Games*. The first six pages present the main results. The proofs start on page 7.

## What the bounds say

The unknown input is an $n\times n$ rational payoff matrix with entries in $[0,1]$. In each round, the algorithm fixes every address before seeing any of that round’s answers. Each distinct entry costs one query. Computation between rounds is unrestricted. At accuracy $s$, the joint task requires both a value estimate within $s/2$ and strategies with full saddle-point gap at most $s$, on the same run with probability at least $2/3$ on each input.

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
- **Download a versioned copy.** The [v1.0 release](https://github.com/hhaa0716/zero-sum-matrix-games-query-rounds/releases/tag/v1.0) includes both PDFs, the Lean bundle, the supplementary computations, and checksums.

## Research provenance

The human contributor posed the questions and directed the investigation. OpenAI’s ChatGPT, including Codex agents, carried out most of the mathematical investigation, drafting, implementation, and Lean formalization. The manuscripts are distributed without an author byline as preprints.
