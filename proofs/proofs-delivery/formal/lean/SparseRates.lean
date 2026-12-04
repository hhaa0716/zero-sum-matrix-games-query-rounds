import SparseOuter
import BudgetMatch

/-! Explicit absolute constants in the two sparse rates, with the same
subquadratic predicate used for the §8 lower bound. -/

namespace Paper01.Upper.SparseRates
open Filter SparseOuter HiddenPath.RoundBound

noncomputable def batchConstant : ℝ :=
  (((2:ℝ) + 2*(Real.sqrt 4+1)) * (Real.sqrt (8/5)/(Real.sqrt (8/5)-1)) * Real.sqrt 8)

noncomputable def entryConstant : ℝ :=
  35 * ((8/5:ℝ)^(3/2:ℝ)/((8/5:ℝ)^(3/2:ℝ)-1)) * (8:ℝ)^(3/2:ℝ)

theorem positive_constants : 0 < batchConstant ∧ 0 < entryConstant := by
  have root : 1 < Real.sqrt (8/5:ℝ) := by
    have := Real.sqrt_lt_sqrt (by norm_num : 0 ≤ (1:ℝ)) (by norm_num : (1:ℝ)<8/5)
    simpa using this
  have power : 1 < (8/5:ℝ)^(3/2:ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
  simp only [batchConstant, entryConstant]
  exact ⟨by positivity, by positivity⟩

theorem batch_rate (s : ℝ) : roundsBound s = batchConstant/Real.sqrt s := rfl

theorem entry_rate (n d : ℕ) (s : ℝ) (hs : 0 < s) :
    entriesBound n d s = entryConstant*n*(d:ℝ)^2*s^(-(3/2):ℝ) := by
  rw [Real.rpow_neg hs.le]
  unfold entriesBound entryConstant
  rw [Real.div_rpow (by norm_num : (0:ℝ) ≤ 8) hs.le]
  ring

theorem entries_subquadratic (d : ℕ) (s : ℝ) (hs : 0 < s) :
    Subquadratic (fun n => entriesBound n d s) := by
  apply BudgetMatch.linear_budget_subquadratic (entryConstant*(d:ℝ)^2*s^(-(3/2):ℝ))
  filter_upwards with n
  rw [entry_rate n d s hs]
  exact le_of_eq (by ring)

theorem capped_entries_subquadratic (d : ℕ) (s : ℝ) (hs : 0 < s) :
    Subquadratic (fun n => min (n^2:ℝ) (entriesBound n d s)) := by
  intro c hc
  obtain ⟨n₀, h⟩ := entries_subquadratic d s hs c hc
  exact ⟨n₀, fun n hn => (min_le_right _ _).trans (h n hn)⟩

#print axioms entry_rate
#print axioms capped_entries_subquadratic
end Paper01.Upper.SparseRates
