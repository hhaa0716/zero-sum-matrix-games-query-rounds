import PrecisionBudget
import Mathlib.Tactic.FieldSimp

/-! At fixed precision the grouped schedule with a = 1/4 also fits the
first general-matrix query allowance in Theorem 1. This compares the two
budget expressions, independently of algorithm correctness. -/

namespace Paper01.FixedDenseBudget

open Filter PrecisionBudget

theorem quarter_to_three_halves {s x : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hx : 2/s ≤ x) :
    budget (1/4) x s ≤ 16 * s ^ (-(7/2:ℝ)) * x ^ (3/2:ℝ) * Real.log (2*x) := by
  have h2 : 2 ≤ 2/s := (le_div_iff₀ hs).mpr (by linarith)
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hlog := Real.log_le_log (by positivity : (0:ℝ) < 2/s) hx
  have hlx := Real.log_nonneg hx1
  have hls := Real.log_nonneg (show 1 ≤ 2/s by linarith)
  have hsX : Real.log (2*x/s) = Real.log (2/s) + Real.log x := by
    rw [← Real.log_mul (by positivity : (2/s:ℝ) ≠ 0) hx0.ne']
    congr 1
    ring
  have square : Real.log (2*x/s)^2 ≤ 4 * (Real.log x)^2 := by
    rw [hsX]
    nlinarith [mul_nonneg (sub_nonneg.mpr hlog) (show 0 ≤ 3*Real.log x + Real.log (2/s) by linarith)]
  have power : Real.log x ≤ 4*x^(1/4:ℝ) := by
    convert Real.log_le_rpow_div hx0.le (by norm_num : (0:ℝ) < 1/4) using 1
    ring
  have log' : Real.log x ≤ Real.log (2*x) := Real.log_le_log hx0 (by linarith)
  have factors : (Real.log x)^2 ≤ (4*x^(1/4:ℝ)) * Real.log (2*x) := by
    rw [pow_two]
    exact mul_le_mul power log' hlx (by positivity)
  have comb : x^(1+(1/4:ℝ)) * x^(1/4:ℝ) = x^(3/2:ℝ) := by
    rw [← Real.rpow_add hx0]
    norm_num
  unfold budget
  calc
    _ ≤ x^(1+(1/4:ℝ)) * s^(-(7/2:ℝ)) * (4*((4*x^(1/4:ℝ))*Real.log (2*x))) :=
      mul_le_mul_of_nonneg_left (square.trans (mul_le_mul_of_nonneg_left factors (by norm_num))) (by positivity)
    _ = _ := by rw [← comb]; ring

/-- The constant multiplying the first allowance may depend on the fixed s,
exactly as in O_s. This implication alone has no algorithm as its conclusion. -/
theorem fixed_precision_allowance {s C : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hC : 0 ≤ C)
    (q : ℕ → ℝ) (hq : ∀ᶠ n in atTop, q n ≤ C * budget (1/4) n s) :
    ∀ᶠ n in atTop,
      q n ≤ (16 * C * s^(-(7/2:ℝ))) * (n:ℝ)^(3/2:ℝ) * Real.log (2*(n:ℝ)) := by
  filter_upwards [hq, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2/s)] with n hn hcut
  calc
    _ ≤ C * budget (1/4) n s := hn
    _ ≤ _ := mul_le_mul_of_nonneg_left (quarter_to_three_halves hs hs1 hcut) hC
    _ = _ := by ring

#print axioms fixed_precision_allowance

end Paper01.FixedDenseBudget
