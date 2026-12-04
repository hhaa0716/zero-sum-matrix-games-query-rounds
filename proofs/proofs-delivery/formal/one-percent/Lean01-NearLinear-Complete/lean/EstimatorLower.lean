import EstimatorBound
import RandomTransfer

/-! Section 8, value estimation: worst-input expected query lower bound
for randomized algorithms with whole adaptive batches. Legal inputs are
the two hidden-bit oracles on independently permuted labels. The exact
saddle values of these same oracles are established in PathValueBridge. -/

open MeasureTheory Paper01.Adaptive Paper01.Path Paper01.PathCollision
open Paper01.RandomTransfer HiddenPath.Truncation

namespace Paper01.Estimation

abbrev FamilyInput (n : ℕ) := Bool × World n

def inputTable {n k : ℕ} (h : k + 1 ≤ n) (i : FamilyInput n) : Cell n → ℚ :=
  oracle (labels h i.2) i.1

noncomputable def target (k : ℕ) (b : Bool) : ℝ :=
  if b then 1/2 + 1/(2*(k:ℝ)*(k+1)) else 1/2

/-- Suppose every labeled input has expected query cost at most q and
a value estimate within s with probability at least 2/3. Then q is
quadratic in n for fixed k. All probabilities below are over the
algorithm's own coins, separately for *each* fixed input. -/
theorem estimator_expected_queries {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n k rounds : ℕ} (hk : 0 < k) (hr : rounds ≤ 2*k)
    (hn : 4*k+2 ≤ n) (hscale : 192*k ≤ n^2) (s q : ℝ)
    (hs : s < 1/(4*(k:ℝ)*(k+1))) (hq : 0 ≤ q)
    (ask : Ω → Rule (Cell n) ℚ) (out : Ω → Transcript (Cell n) ℚ → ℝ)
    (mcost : ∀ i, Measurable (fun ω =>
      queryCount (history ask (inputTable (by omega : k+1 ≤ n)) rounds i ω)))
    (icost : ∀ i, Integrable (fun ω =>
      ((queryCount (history ask (inputTable (by omega : k+1 ≤ n)) rounds i ω) : ℕ) : ℝ)) μ)
    (expected : ∀ i, (∫ ω, ((queryCount (history ask
      (inputTable (by omega : k+1 ≤ n)) rounds i ω) : ℕ) : ℝ) ∂μ) ≤ q)
    (mwin : ∀ i, MeasurableSet {ω | |out ω (history ask
      (inputTable (by omega : k+1 ≤ n)) rounds i ω) - target k i.1| ≤ s})
    (correct : ∀ i, (2/3 : ℝ) ≤ μ.real {ω | |out ω (history ask
      (inputTable (by omega : k+1 ≤ n)) rounds i ω) - target k i.1| ≤ s}) :
    (n:ℝ)^2/(2304*(k:ℝ)) ≤ q := by
  classical
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hn' : 4*(k:ℝ)+2 ≤ n := by exact_mod_cast hn
  have hscale' : 192*(k:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hscale
  apply quadratic_lower_bound (n:ℝ) (k:ℝ) q hk' hq hn' hscale'
  apply average_after_capping μ ask (inputTable (by omega : k+1 ≤ n)) rounds
    (fun i ω tr => |out ω tr - target k i.1| ≤ s) q _ mcost icost expected mwin correct
  intro ω
  exact capped_input_count (n := n) (k := k) (by omega) (ask ω) (out ω)
    rounds ⌈12*q⌉₊ hr s hs

#print axioms estimator_expected_queries
end Paper01.Estimation
