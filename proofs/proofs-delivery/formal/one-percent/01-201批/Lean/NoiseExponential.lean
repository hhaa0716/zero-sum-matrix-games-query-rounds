import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Numerical exponential estimates for the lower tail of a Bernoulli grid. -/
namespace Paper01.Full201.Noise

theorem moment_le_exp (g d : ℕ) (hd : 0 < d) :
    (1 - 1/(2*(d:ℝ)))^g ≤ Real.exp (-(g:ℝ)/(2*d)) := by
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have h2 : (0:ℝ) < 2*d := by positivity
  have hn : 0 ≤ (1:ℝ) - 1/(2*d) := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ h2).2
    linarith
  calc
    _ ≤ (Real.exp (-(1/(2*(d:ℝ)))))^g := by
      apply pow_le_pow_left₀ hn
      linarith only [Real.add_one_le_exp (-(1/(2*(d:ℝ))))]
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

theorem exp_le_weight (g d x : ℕ) (hd : 0 < d)
    (hx : (x:ℝ) < (g:ℝ)/(2*d)) :
    Real.exp (-(3*(g:ℝ))/(8*d)) ≤ (1/2:ℝ)^x := by
  have hlog : Real.log 2 ≤ 3/4 := by linarith only [Real.log_two_lt_d9]
  have h2 : (0:ℝ) < 2*d := by positivity
  have hb := (lt_div_iff₀ h2).1 hx
  have hxlog := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg x)
  have hc : -(3*(g:ℝ))/(8*d) ≤ (x:ℝ)*(-Real.log 2) := by
    calc
      _ ≤ -(x:ℝ)*(3/4) := by
        apply (div_le_iff₀ (by positivity)).2
        linarith only [hb]
      _ ≤ _ := by linarith only [hxlog]
  calc
    _ ≤ Real.exp ((x:ℝ)*(-Real.log 2)) := Real.exp_le_exp.mpr hc
    _ = _ := by rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num)]; simp

#print axioms moment_le_exp
#print axioms exp_le_weight
end Paper01.Full201.Noise
