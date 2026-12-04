import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The varying-precision corollary of §5. Once the explicit query budget
is available, its subquadratic range follows also for a sequence of accuracies
depending on dimension. No independence or regularity of this sequence is used. -/

namespace Paper01.PrecisionBudget
open Filter Asymptotics

/-- The printed, uncapped expression at dimension x and accuracy s. -/
noncomputable def budget (a x s : ℝ) : ℝ :=
  x ^ (1+a) * s ^ (-(7/2:ℝ)) * (Real.log (2*x/s))^2

theorem budget_le_power_log {a b x s : ℝ} (hx : 2 ≤ x)
    (hs₁ : s ≤ 1) (hl : x ^ (-b) ≤ s) :
    budget a x s ≤ (2+b)^2 * (x ^ (1+a+b*(7/2)) * (Real.log x)^2) := by
  have hx₀ : 0 < x := by linarith
  have hlow := Real.rpow_pos_of_pos hx₀ (-b)
  have hs₀ := hlow.trans_le hl
  have hp : s ^ (-(7/2:ℝ)) ≤ x ^ (b*(7/2)) := by
    calc
      _ ≤ (x^(-b)) ^ (-(7/2:ℝ)) := Real.rpow_le_rpow_of_nonpos hlow hl (by norm_num)
      _ = _ := by rw [← Real.rpow_mul hx₀.le]; congr 1; ring
  have harg : 2*x/s ≤ x ^ (2+b) := by
    calc
      _ ≤ 2*x/(x^(-b)) := div_le_div_of_nonneg_left (by positivity) hlow hl
      _ = 2*x*x^b := by rw [Real.rpow_neg hx₀.le, div_inv_eq_mul]
      _ ≤ x*x*x^b := by gcongr
      _ = _ := by rw [Real.rpow_add hx₀, Real.rpow_two]; ring
  have hlog := Real.log_le_log (by positivity) harg
  rw [Real.log_rpow hx₀] at hlog
  have hln : 0 ≤ Real.log (2*x/s) :=
    Real.log_nonneg ((le_div_iff₀ hs₀).2 (by linarith))
  have hl2 := pow_le_pow_left₀ hln hlog 2
  unfold budget
  calc
    _ ≤ x ^ (1+a) * x ^ (b*(7/2)) * ((2+b)*Real.log x)^2 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity)) hl2
        (sq_nonneg _) (by positivity)
    _ = _ := by rw [← Real.rpow_add hx₀]; ring

/-- Polynomial slack absorbs the logarithmic factor even arbitrarily
close to, but strictly inside, the stated exponent range. -/
theorem power_log_subquadratic {p : ℝ} (hp : p < 2) :
    (fun n : ℕ => (n:ℝ)^p * (Real.log (n:ℝ))^2)
      =o[atTop] (fun n : ℕ => (n:ℝ)^2) := by
  have hlog := isLittleO_log_rpow_rpow_atTop (2:ℝ) (sub_pos.mpr hp)
  have h := (isBigO_refl (fun x : ℝ => x^p) atTop).mul_isLittleO hlog
  have hreal : (fun x : ℝ => x^p * (Real.log x)^2) =o[atTop] fun x : ℝ => x^2 := by
    apply h.congr'
    · filter_upwards with x
      simp only [Real.rpow_two]
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      change x ^ p * x ^ (2-p) = x^2
      rw [← Real.rpow_add hx, add_sub_cancel, Real.rpow_two]
  exact hreal.comp_tendsto tendsto_natCast_atTop_atTop

/-- For any accuracy sequence eventually in [n^(-b),1], and any nonnegative
cost bounded by a constant times the paper's capped budget, the expected
or deterministic query cost is o(n²) whenever b < 2(1-a)/7. -/
theorem varying_precision_subquadratic (a b C : ℝ)
    (hb : b < 2*(1-a)/7) (hC : 0 ≤ C) (s q : ℕ → ℝ)
    (precision : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-b) ≤ s n ∧ s n ≤ 1)
    (cost : ∀ᶠ n : ℕ in atTop,
      0 ≤ q n ∧ q n ≤ C * min ((n:ℝ)^2) (budget a n (s n))) :
    q =o[atTop] (fun n : ℕ => (n:ℝ)^2) := by
  have hp : 1+a+b*(7/2) < 2 := by linarith
  have hsmall := (power_log_subquadratic hp).const_mul_left (C*(2+b)^2)
  refine (IsBigO.of_norm_eventuallyLE ?_).trans_isLittleO hsmall
  filter_upwards [precision, cost, eventually_ge_atTop (2:ℕ)] with n hs hq hn
  rw [Real.norm_of_nonneg hq.1]
  calc
    q n ≤ C * min ((n:ℝ)^2) (budget a n (s n)) := hq.2
    _ ≤ C * budget a n (s n) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC
    _ ≤ _ := by
      rw [mul_assoc C]
      exact mul_le_mul_of_nonneg_left (budget_le_power_log (by exact_mod_cast hn) hs.2 hs.1) hC

#print axioms varying_precision_subquadratic
end Paper01.PrecisionBudget
