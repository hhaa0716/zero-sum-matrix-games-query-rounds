import CrossParameters
import Mathlib.Analysis.Complex.ExponentialBounds

namespace BinaryReduction.CrossParameters

/-- The entropy term for all empirical strategies and thresholds is linear
in the support length and logarithmic in the matrix dimension. -/
theorem L_bound (n : ℕ) (hn : 0<n) (s : ℝ) :
    (L n s : ℝ) ≤ 20 * ((k n s : ℝ)+1) * Real.log (2*(n:ℝ)) := by
  let j := k n s
  let x := Real.log ((n^j * (n+1) : ℕ) : ℝ) - Real.log (1/6)
  let h := Real.log (2*(n:ℝ))
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0:ℝ) < n := by linarith
  have hh : 1 ≤ 2*h := by
    have he := Real.log_le_log (by norm_num : 0 < (2:ℝ))
      (by linarith : (2:ℝ) ≤ 2*n)
    dsimp [h]
    linarith [Real.log_two_gt_d9]
  have hbase : Real.log (n:ℝ) ≤ h := Real.log_le_log hn' (by linarith)
  have hsucc : Real.log ((n:ℝ)+1) ≤ h := Real.log_le_log (by positivity) (by linarith)
  have hrepr : x = (j:ℝ)*Real.log (n:ℝ) + Real.log ((n:ℝ)+1) + Real.log 6 := by
    dsimp only [x]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, one_div, Real.log_inv]
    ring
  have hx0 : 0 ≤ x := by
    rw [hrepr]
    have l₁ := Real.log_nonneg hn1
    have l₂ := Real.log_nonneg (by linarith : (1:ℝ) ≤ n+1)
    have l₃ := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 6)
    positivity
  have hx : x ≤ (j:ℝ)*h+h+5 := by
    rw [hrepr]
    have h6 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6)
    linarith [mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg j)]
  have round := Nat.ceil_lt_add_one hx0
  change ((1+⌈x⌉₊:ℕ):ℝ) ≤ 20 * ((j:ℝ)+1) * h
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg j) (show 0 ≤ h by linarith)]

#print axioms L_bound
end BinaryReduction.CrossParameters
