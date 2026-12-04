# Variable precision in the payoff-query model

These modules extend the paper's frozen Lean 4.33.1 proofs. The model fixes the query rule and decoder before the matrix, counts requests in the original transcript model (a cached run pays once per distinct address), and tests success separately on each admissible input. The paper counts the maximum number of batches. The new upper bounds also give pathwise query limits; a joint guarantee uses one success event for both outputs.

## Rebuild and kernel replay

Build the distributed frozen projects first, including `formal/gap/project` and its dependencies. With the exact Lean revision and third-party dependencies described in the frozen source bundle, run

```text
python replay.py --lean-bin PATH_TO_LEAN_BIN --frozen PATH_TO_FORMAL --packages PATH_TO_PINNED_PACKAGES --report curve-replay.json
```

The command compiles the addenda from source into a fresh temporary object directory, checks the printed axioms, and replays the new declarations using `LeanChecker.replayFromImports`. A flattened frozen build may be supplied with `--lib PATH_TO_FROZEN_OBJECTS`. To inspect an individual result, pass `--target MODULE`; its local prerequisites are compiled as well. The JSON report records the exact source hashes and replayed module names.

## Original model and decoder

- `Paper01.CurveJoint.of_private_rule` records one joint event, then compresses the private tape into a finite success signature on the binary input class. Each representative still meets the pathwise bill.
- `Paper01.CurveJoint.public_correct` converts the decoded midpoint and both empirical strategies to the paper's output type without changing their payoff evaluations.
- `Paper01.CurveJoint.full_table` covers the one-batch exhaustive branch. Its exact saddle certificate is valid on every rational matrix; it requires only the paper's unlimited computation between batches.
- `Paper01.CurveJoint.project` turns a binary joint solver with a hard budget into a solver for either separate task, even when only the joint success event was initially declared measurable. The finite signature avoids a hidden measurability assumption on the individual outputs.

## The binary joint upper bound in Appendix F.5

`CurveJointEvent` applies the multiplicative-weights potential bound to the joint terminal event. The two empirical mixed strategies certify both endpoints of the payoff interval. A coupling transfers this event from independent ideal updates to selections from the pre-read pools. `CurveJointMain` uses the public decoder on the actual, paid query record and invokes the finite compression above.

`Paper01.CurveJoint.uniform` gives one threshold in the dimension that works for all precisions `0 < s ≤ 1`. In at most `2050/s` batches the algorithm estimates the value to absolute error `s/2` and produces strategies with full gap at most `s`, simultaneously with probability at least `2/3` on every binary matrix. Every execution pays at most `min(n²,6150 n log(n)/s²)`. `Paper01.CurveJoint.inverse_log` specializes the actual original-model rule to `s=1/log(n)`. Its bounds are `2050 log(n)` batches and `min(n²,6150 n log³(n))` queries. The query rule, decoder and private probability law are chosen before the matrix. Each matrix determines its own measurable joint success event.

## Joint estimation and strategies on all rational matrices in Appendix F.5

`Paper01.CurveRationalConfidence.uniform` in `CurveConfidenceUniform.lean` proves the joint guarantee for every rational matrix with entries in `[0,1]`. A single dimension threshold suffices for every precision `1/log n ≤ s ≤ 1`. For each fixed matrix, the same output has value error at most `s/2` and full saddle gap at most `s` with probability at least `5/6`. The rule uses at most `4100/s` batches and pays for at most `min(n²,24600 n log(n)/s²)` physical entries on every private tape. In the same module, `Paper01.CurveRationalConfidence.inverse_log_uniform` takes `s=1/log n` to obtain `4100 log n` batches and `min(n²,24600 n log³ n)` paid entries.

The uniform proof runs the virtual binary procedure at precision `s/2`. The block width and candidate-pool size use the physical dimension. The time horizon still covers the virtual board of size `n d ≤ n²`. `CurvePhysicalUniform.resources` supplies the pathwise resource bounds and `CurveUniformTolerance` checks the error allowance uniformly in `s`. An additional specialization using virtual precision `1/(2 log(n d))` appears in `Paper01.CurveRationalConfidence.inverse_log` and `Paper01.CurveRational.inverse_log`. The latter uses the original model's `HardAlgorithm` predicate with success threshold `2/3`.

The proof runs binary multiplicative weights on a virtual matrix. Each payoff is rounded down at denominator `d = ceil(8 log n)` and represented by a binary circulant block. Its row and column averages equal the rounded payoff. The virtual matrix has the value of the rounded game, and projecting any virtual strategy pair can only decrease its full saddle gap. Moving back from the rounded to the original matrix adds at most `1/d` to the value error and to the gap of a fixed strategy pair.

`CurvePhaseCompiler` and `CurveProjectedMW` recover the virtual trajectory from public phase labels, physical rectangles and the selected physical rows and columns. All costs are counted on the physical query transcript. The finite private law is chosen using joint success outcomes on the finite set of virtual bit matrices. This choice precedes the quantifier over the infinitely many rational inputs. `CurvePhysicalCost.resources` supplies the parameters for the inverse-log endpoint, and `CurveRoundTransfer.good` transfers the two tests for the same decoded report. The direct fractional-weight update and the later threshold LP argument in the manuscript are separate proofs.

The [rational joint replay record](rational-joint-replay.json) covers all 16 local modules used by the three entry points. Each module was rebuilt from source against the frozen libraries, then checked in a separate Lean kernel process. To reproduce this selection, add `--target CurveRationalMain --target CurveConfidenceEndpoint --target CurveConfidenceUniform` to the command above. The optional `--work-dir DIRECTORY` keeps the objects and logs for resuming the same run.
