import StageBudget
import Mathlib.Tactic.IntervalCases

/-! Exact scheduled round count for the sparse algorithm at precision 1/100. -/

namespace Paper01.Upper.SparseExample

open StageBudget

/-- Ten trials are required by the geometric stopping rule. -/
theorem stages_one_percent : stages (1 / 100) (by norm_num) = 10 := by
  have hu : stages (1 / 100) (by norm_num) ≤ 10 := by
    by_contra! h
    have hactive := active (s := 1 / 100) (by norm_num) h
    norm_num [width] at hactive
  have hfinal := stopped (s := 1 / 100) (by norm_num)
  generalize stages (1 / 100) (by norm_num) = r at *
  interval_cases r <;> norm_num [width] at *

private def innerSteps : ℕ → ℕ
  | 0 => 6
  | 1 => 8
  | 2 => 10
  | 3 => 12
  | 4 => 15
  | 5 => 19
  | 6 => 24
  | 7 => 30
  | 8 => 38
  | _ => 47

private theorem rounded_inner_steps (j : ℕ) (hj : j < 10) :
    ⌈Real.sqrt (4 / tolerance j)⌉₊ = innerSteps j := by
  interval_cases j <;>
    apply (Nat.ceil_eq_iff (by decide)).2 <;>
    rw [Real.lt_sqrt (by positivity), Real.sqrt_le_iff] <;>
    norm_num [innerSteps, tolerance, width]

/-- Includes the two setup batches of each trial and the two batches per inner step. -/
theorem scheduled_batches_one_percent :
    ∑ j ∈ Finset.range (stages (1 / 100) (by norm_num)),
      trialBatches 2 2 4 j = 438 := by
  rw [stages_one_percent]
  calc
    _ = ∑ j ∈ Finset.range 10, (2 + 2 * innerSteps j) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [trialBatches, rounded_inner_steps j (Finset.mem_range.mp hj)]
    _ = 438 := by norm_num [Finset.sum_range_succ, innerSteps]

end Paper01.Upper.SparseExample
