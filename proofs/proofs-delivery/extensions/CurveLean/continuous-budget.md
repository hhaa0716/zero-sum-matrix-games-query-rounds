# The continuous query-budget law

The entry point is `Paper01.CurveBudgetOptimal.order`. Set `x = log n`, allow absolute value error `1/(2x)` and full saddle gap `1/x`, and fix a real budget `Q` between `n x⁴` and `n²/(1000x²)`, including both endpoints. On binary matrices and on matrices with rational payoffs in `[0,1]`, the optimal worst-path batch count for each of the three tasks has order

```text
x / sqrt(log(Q/n)).
```

The dimension threshold and both comparison constants are uniform over the budget interval, input class and task. The optimum is the least batch horizon of an algorithm whose expected bill on every input is at most `Q`, with per-input success probability at least two thirds. The lower bound allows arbitrary private probability spaces. The upper construction also respects its query cap on unsuccessful paths. The joint task tests both outputs on the same run. The module proves that the budget interval is eventually nonempty and specializes the claim to the three budgets in the paper.

## Where to start reading

* `CurveTierUniform.fixed_budget` gives the three-task upper bound for each fixed power `p > 3`. Its batch constant may depend on `p`. For each positive query coefficient the dimension threshold can be enlarged, and the batch constant is preserved.
* `CurveTierCompose.shared` combines a finite coarse tape with the original paid multiscale threshold protocol. It localizes the value to within one quarter of the fine window's width. When the pilot and grid certificates are valid, the first grid reply must provide a row certificate and the last must provide a column certificate. The decoder combines the first column certificate with the immediately preceding row certificate. The same estimate and strategies succeed with probability at least three quarters. This implements the stated fixed-power guarantee through a localized parallel grid.
* `CurveHighUpperModel.upper` instantiates the two-scale full grid with clipping exponent `f/(4x)` at higher budgets, where `f = log(Q/n)`. `CurveBudgetStitch.upper_curve` joins this regime to the fixed-power guarantee at `f = 128 log x` while keeping constants independent of the actual budget.
* `CurveAllTaskLower.binary_block` applies the finite hidden-action collision theorem to both value discrimination and strategy search. `CurveContinuousLower.middle` chooses integer gate, prefix and alphabet parameters after the dimension and budget have been given. `CurveAllTaskHigh.upper_regime` supplies the complementary one-letter regime.
* `CurveBudgetOptimalMain` proves the bounds on the actual minimum over admissible algorithms. Its definition also supports random tapes in higher type universes and records a concrete pathwise-bounded upper witness.

## Verification

Run the command in [README.md](README.md) with `--target CurveBudgetOptimalMain` to rebuild the complete local closure. The [continuous-budget replay record](frontier-complete-replay.json) covers all 38 local modules. Each was rebuilt from source against the frozen libraries and replayed in a separate Lean kernel process. The 38 source and object digests agree with the [entry record](frontier-entry-record.json). The fixed-power theorem was also rebuilt and replayed from a separate empty object directory. Its [replay record](tier-uniform-replay.json) covers its 21 local modules. The four public declarations in `CurveBudgetOptimalMain` use only `propext`, `Classical.choice` and `Quot.sound`.

This audit covers the dimension and budget ranges stated above. Appendix F.8, the unrestricted strict-budget endpoint and the numerical experiments have separate verification statuses.
