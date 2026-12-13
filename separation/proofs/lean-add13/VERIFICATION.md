# Lean verification addendum to the thirteenth manuscript

The manuscripts and the original release are unchanged. This supplement updates the scope of the checks described in the manuscript. It includes 29 proof modules, the [entry points](Claims.lean), their [types and axioms](evidence/Claims.log), a [machine-readable index](index.json) and the [build record](evidence/result.json).

## Main results

1. The existing `Review.Manuscript.theoremOne` concerns the probability of joint success on one transcript and the expected number of distinct reads. The uniform upper bound in that statement uses a previously proved construction. Existence of a query algorithm and the additional batch guarantees have separate proofs.
2. [Rational8](src/Rational8.lean) proves `Review.Manuscript.FiniteLaw.theorem8`. The finite tape can use rational masses, retaining the pathwise cost cap, round count and success threshold of 3/4 for every input. A finite tape has only finitely many events. A sequence of rational-linear maps into the rationals converges pointwise to the identity after inclusion into the reals. Choose one map preserving positivity for all positive masses and positive event slacks, then normalize by the image of 1. Rational linearity preserves tight constraints. This proves existence without a bit-complexity or running-time bound.
3. [Printed20](src/Printed20.lean) proves `Review.Manuscript.Printed.theorem20` and `Review.Manuscript.Printed.maximum_separation`. For $ns^2>\sqrt n$, the proof uses the core of Theorem 10 at exponent 1/4. The middle range reuses the two-level priors, charging argument and weighted hybrid. At finer precisions, a relaxation to the boundary of that range suffices. The last lines of the joint log record a traversal of proof dependencies. The new maximum-ratio proof reaches `Matched.core` and bypasses the older seventh-power estimate. Both proofs share intermediate lemmas.

## Applications

**Appendix G.2.** [The threshold](src/G2Threshold.lean) covers approximate Nash and coarse correlated equilibrium with a query returning two rational payoffs. The model uses a measurable private tape, first stopping, expected distinct profiles and pointwise success probability at least 2/3. For fixed $0<\varepsilon<1$ the cost is linear exactly when $\varepsilon\ge 1/2$. Below that threshold the ratio to $n$ diverges. Below 1/4 the lower bound is $\Omega_\varepsilon(n\log\log n)$. The additional algorithms for positive slack are outside this result.

**Appendix G.4.** [The target-time results](src/G4Result.lean) use conditional reward distributions on the real line. Kernels may depend on the history and the current action pair. Supports lie in $[-1,1]$ almost surely and the conditional mean is the corresponding matrix entry. The public strategy is measurable on each discrete action path. The score integrates the continuation probability recursively. No separate representation theorem for processes on arbitrary filtered probability spaces is assumed as an input or proved here.

Let $B=(n/s^2)(\min\{\log n,\log(1+s^{-2}\log n)\}+\log(1/\rho))$. The cost is the least number of observations before the actual pair played at the next round meets the target.

- `polynomial` proves matching bounds of order $B$ for fixed $0<\beta\le\alpha<1/2$, $n^{-\alpha}/2\le s\le n^{-\beta}$, $s\le s_0<1/2$ and $0<\rho\le1/3$, for all sufficiently large $n$.
- `high_confidence` proves $B/30\le N\le12000B$ for $n\ge100$, $0<s<1/2$ and $0<\rho\le1/n$.
- For the full range up to fixed $s_0<1/2$, `all_lower` includes the finite-table strategy lower bound and the confidence term. `attainable` gives an upper bound of $6000(n/s^2)(\log n+\log(1/\rho))$. At constant failure probability the sharp upper bound for fixed accuracy and the sharp noisy lower bound near and below $n^{-1/2}$ remain paper arguments.

The upper bound probes all actions, averages the internal strategies and uses a potential based on inverse products of probabilities. One extra observed action turns a real reward into a public sign. Both rounds are charged. The proof of the confidence term uses the logarithm of a shifted failure probability. The reduction to exact binary queries retains repeated plays in the public history and caches matrix reads.

## Evidence and limitations

A strict rebuild and LeanChecker replay covered all 29 added modules. The 76 joint axiom checks reported only `propext`, `Classical.choice` and `Quot.sound`. The replay uses the same Lean kernel version. The 1,405 prior project objects were checked against their recorded hashes. The source and log hashes of 18 earlier semantic supplements were also compared. Reuse of prior evidence is documented separately from the new replay.

The 27 numbered manuscript items are cross-referenced by 49 entries. For the public interface in Lemma 7 and the quantifier order in Lemma 22, also read the earlier `PaperExternalPublic` and `PaperSample` supplements. An entry in the index does not certify a line-by-line equivalence between the text and formalization. The full applications, extra claims after Theorem 20 and companion volume are outside the verified scope. Human review of model correspondence and priority remains necessary.
