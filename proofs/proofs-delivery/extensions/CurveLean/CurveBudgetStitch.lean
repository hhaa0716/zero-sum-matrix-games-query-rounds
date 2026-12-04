import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! Uniform interpolation across the fixed logarithmic threshold used by the
two-scale grid. P retains the original algorithm, success law and resources;
the comparison changes only the numerical budget envelope. -/
namespace Paper01.CurveBudgetStitch
open Filter

theorem lower_interval {P : ℕ → ℕ → ℕ → Prop} {C L : ℝ} (_hC : 0<C) (hL : 0≤L)
    (fixed : ∀ᶠ n : ℕ in atTop, ∃ R Q : ℕ, P n R Q ∧
      (R:ℝ) ≤ L*(Real.log n/Real.sqrt (Real.log (Real.log n))) ∧
      (Q:ℝ) ≤ C*n*(Real.log n)^(7/2:ℝ)) :
    ∀ᶠ n : ℕ in atTop, ∀ f : ℝ, 4*Real.log (Real.log n) ≤ f →
      f ≤ 128*Real.log (Real.log n) →
      ∃ R Q : ℕ, P n R Q ∧ (R:ℝ) ≤ (12*L)*(Real.log n/Real.sqrt f) ∧
        (Q:ℝ) ≤ n*Real.exp f := by
  have loglim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [fixed,loglim.eventually_ge_atTop (C^2),
    loglim.eventually_ge_atTop 1,(Real.tendsto_log_atTop.comp loglim).eventually_ge_atTop 1] with n ready hK hx1 hy1
  let x := Real.log (n:ℝ)
  let y := Real.log x
  change C^2 ≤ x at hK
  change 1 ≤ x at hx1
  change 1 ≤ y at hy1
  have xp : 0<x := by linarith
  have yp : 0<y := by linarith
  intro f low high
  change 4*y ≤ f at low
  change f ≤ 128*y at high
  have fp : 0<f := by linarith
  obtain ⟨R,Q,alg,hr,hq⟩ := ready
  have bound : Real.sqrt f ≤ 12*Real.sqrt y := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    nlinarith only [high,Real.sq_sqrt yp.le,yp]
  have scale : x/Real.sqrt y ≤ 12*(x/Real.sqrt f) := by
    rw [←mul_div_assoc]
    apply (div_le_div_iff₀ (Real.sqrt_pos.mpr yp) (Real.sqrt_pos.mpr fp)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left bound xp.le]
  have coefficient : C ≤ x^(1/2:ℝ) := by
    rw [←Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le hK
  have absorb : C*x^(7/2:ℝ) ≤ Real.exp f := calc
    _ ≤ x^(1/2:ℝ)*x^(7/2:ℝ) := by gcongr
    _ = x^((1/2:ℝ)+7/2) := (Real.rpow_add xp _ _).symm
    _ = Real.exp (4*y) := by
      rw [Real.rpow_def_of_pos xp]
      change Real.exp (y*(1/2+7/2)) = _
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr low
  refine ⟨R,Q,alg,hr.trans ?_,hq.trans ?_⟩
  · calc
      _ ≤ L*(12*(x/Real.sqrt f)) := mul_le_mul_of_nonneg_left scale hL
      _ = _ := by ring
  · calc
      _ = (n:ℝ)*(C*x^(7/2:ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left absorb (Nat.cast_nonneg _)

theorem upper_curve {P : ℕ → ℕ → ℕ → Prop} {C L : ℝ} (hC : 0<C) (hL : 0≤L)
    (fixed : ∀ᶠ n : ℕ in atTop, ∃ R Q : ℕ, P n R Q ∧
      (R:ℝ) ≤ L*(Real.log n/Real.sqrt (Real.log (Real.log n))) ∧
      (Q:ℝ) ≤ C*n*(Real.log n)^(7/2:ℝ))
    (high : ∀ᶠ n : ℕ in atTop, ∀ f : ℝ, 128*Real.log (Real.log n) ≤ f →
      f ≤ Real.log n → ∃ R Q : ℕ, P n R Q ∧
        (R:ℝ) ≤ 1548*(Real.log n/Real.sqrt f) ∧ (Q:ℝ) ≤ n*Real.exp f) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∀ f : ℝ,
      4*Real.log (Real.log n) ≤ f → f ≤ Real.log n →
      ∃ R Q : ℕ, P n R Q ∧ (R:ℝ) ≤ A*(Real.log n/Real.sqrt f) ∧
        (Q:ℝ) ≤ n*Real.exp f := by
  refine ⟨max (12*L) 1548, lt_of_lt_of_le (by norm_num : (0:ℝ)<1548) (le_max_right ..),?_⟩
  have lim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [lower_interval hC hL fixed,high, lim.eventually_ge_atTop 0] with n left right hx
  intro f low top
  have nonneg : 0 ≤ Real.log n/Real.sqrt f := div_nonneg hx (Real.sqrt_nonneg _)
  by_cases h : f ≤ 128*Real.log (Real.log n)
  · obtain ⟨R,Q,p,r,q⟩ := left f low h
    exact ⟨R,Q,p,r.trans (mul_le_mul_of_nonneg_right (le_max_left ..) nonneg),q⟩
  · obtain ⟨R,Q,p,r,q⟩ := right f (le_of_not_ge h) top
    exact ⟨R,Q,p,r.trans (mul_le_mul_of_nonneg_right (le_max_right ..) nonneg),q⟩

#print axioms lower_interval
#print axioms upper_curve
end Paper01.CurveBudgetStitch
