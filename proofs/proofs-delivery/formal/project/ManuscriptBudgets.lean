import PrecisionBudget
import SparseRates

/-! The moving-parameter examples in the comparison table on page 3. -/
namespace Paper01.ManuscriptBudgets
open Filter Asymptotics Paper01.PrecisionBudget Paper01.Upper

theorem exponent_example {n : ℝ} (hn : 2 ≤ n) :
    budget (1/2) n (n^(-(1/10):ℝ)) ≤
      (21/10:ℝ)^2 * (n^(37/20:ℝ) * (Real.log n)^2) := by
  have h := budget_le_power_log (a:=1/2) (b:=1/10) hn
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)) le_rfl
  norm_num at h ⊢
  exact h

theorem sparse_varying (d : ℕ → ℕ) (s : ℕ → ℝ)
    (hs : ∀ᶠ n : ℕ in atTop, 0 < s n)
    (small : (fun n : ℕ => (d n:ℝ)^2*(s n)^(-(3/2):ℝ)) =o[atTop] (fun n => (n:ℝ))) :
    (fun n : ℕ => min ((n:ℝ)^2) (SparseOuter.entriesBound n (d n) (s n))) =o[atTop]
      (fun n : ℕ => (n:ℝ)^2) := by
  have prod := (isBigO_refl (fun n : ℕ => (n:ℝ)) atTop).mul_isLittleO small
  have withC := prod.const_mul_left SparseRates.entryConstant
  have eq : (fun n : ℕ => (n:ℝ)*(n:ℝ)) = fun n : ℕ => (n:ℝ)^2 := by
    funext n
    ring
  rw [eq] at withC
  apply (IsBigO.of_norm_eventuallyLE ?_).trans_isLittleO withC
  filter_upwards [hs] with n h
  have pos := SparseRates.positive_constants.2
  rw [SparseRates.entry_rate n (d n) (s n) h]
  rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (by positivity))]
  apply (min_le_right ..).trans
  exact le_of_eq (by ring)

end Paper01.ManuscriptBudgets
