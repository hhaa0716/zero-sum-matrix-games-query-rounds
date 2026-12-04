import SearchQueryModel
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! Compatibility of the explicit query counts in the upper bounds with the
quantifiers in the verified lower bound. Fix the precision first. The
statements about particular solver families take their success guarantees as
inputs; this file does not assert the existence of either algorithm. -/
open Filter MeasureTheory Asymptotics
open HiddenPath.RoundBound HiddenPath.Search
open Paper01.Adaptive Paper01.Path Paper01.ValueQueryModel Paper01.SearchQueryModel
open Paper01.PathCollision

namespace Paper01.Upper.BudgetMatch

/-- For fixed b and C even the squared logarithm in the general-matrix
budget leaves it strictly subquadratic when a < 1. The conclusion uses
the very same budget predicate as the lower-bound theorem. -/
theorem fixed_precision_subquadratic {a b C : ℝ} (ha : a < 1)
    (hb : 1 ≤ b) (hC : 0 < C) (q : ℕ → ℝ)
    (budget : ∀ᶠ n : ℕ in atTop,
      q n ≤ C * (n : ℝ) ^ (1 + a) * (Real.log (b * n)) ^ 2) :
    Subquadratic q := by
  intro c hc
  have rate := (isLittleO_log_rpow_rpow_atTop 2 (sub_pos.mpr ha)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hε : 0 < c / (4*C) := by positivity
  have ev := Asymptotics.isLittleO_iff.mp rate hε
  apply Filter.eventually_atTop.mp
  filter_upwards [budget, ev, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop b]
    with n hq hlog hn
  have hn1 : 1 ≤ (n:ℝ) := hb.trans hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hb0 : 0 < b := by linarith
  have ln0 : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg hn1
  have lnb : 0 ≤ Real.log b := Real.log_nonneg hb
  have lelog : Real.log b ≤ Real.log (n:ℝ) := Real.log_le_log hb0 hn
  have aux : Real.log (b * n) ^ 2 ≤ 4 * (Real.log (n:ℝ)) ^ 2 := by
    rw [Real.log_mul hb0.ne' hn0.ne']
    nlinarith [mul_nonneg (sub_nonneg.mpr lelog) (by linarith : 0 ≤ 3 * Real.log (n:ℝ) + Real.log b)]
  have scalar : (Real.log (n:ℝ)) ^ 2 ≤ c / (4*C) * (n:ℝ) ^ (1-a) := by
    simpa only [Function.comp_apply, Real.rpow_two, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg (Real.log (n:ℝ))), abs_of_pos (Real.rpow_pos_of_pos hn0 _)] using hlog
  have power : (n:ℝ) ^ (1+a) * (n:ℝ) ^ (1-a) = (n:ℝ)^2 := by
    rw [← Real.rpow_add hn0, show (1+a)+(1-a)=2 by ring, Real.rpow_two]
  calc
    q n ≤ _ := hq
    _ ≤ C * (n:ℝ)^(1+a) * (4 * (c/(4*C) * (n:ℝ)^(1-a))) := by
      gcongr
      exact aux.trans (mul_le_mul_of_nonneg_left scalar (by norm_num))
    _ = c * (n:ℝ)^2 := by rw [← power]; field_simp

/-- Fixed d and s absorb the sparse theorem's coefficient into C. -/
theorem linear_budget_subquadratic (C : ℝ) (q : ℕ → ℝ)
    (budget : ∀ᶠ n : ℕ in atTop, q n ≤ C * n) : Subquadratic q := by
  intro c hc
  apply Filter.eventually_atTop.mp
  filter_upwards [budget, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (C / c)]
    with n hq hn
  have h := (div_le_iff₀ hc).mp hn
  calc
    q n ≤ C * n := hq
    _ ≤ ((n:ℝ) * c) * n := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

/-- The fixed-a dense budget falls in the regime of the search lower bound,
for dimension-dependent algorithms and tapes. -/
theorem dense_budget_search_lower {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (q : ℕ → ℝ) (B : ℕ) (s : ℝ) (hs : 0 < s) (hsmall : s ≤ 1/64)
    {a b C : ℝ} (ha : a < 1) (hb : 1 ≤ b) (hC : 0 < C)
    (budget : ∀ᶠ n : ℕ in atTop, q n ≤ C * (n:ℝ)^(1+a) * (Real.log (b*n))^2)
    (solves : ∀ n : ℕ, 0 < n → ∃ (ask : Ω n → Rule (Cell n) ℚ)
      (row col : Ω n → RowOutput n), SearchGuarantee (μ n) ask row col B s (q n)) :
    1/(4*Real.sqrt s) < (B:ℝ) :=
  search_batch_order μ q B s hs hsmall (fixed_precision_subquadratic ha hb hC q budget) solves

#print axioms fixed_precision_subquadratic
#print axioms linear_budget_subquadratic
#print axioms dense_budget_search_lower

end Paper01.Upper.BudgetMatch
