import Mathlib

namespace Paper01.GapRationalScale

/-- A deliberately simple explicit growing support regime: if
4k² ≤ log x, then (k!)^4 ≤ x.  Here k is the support cap plus one. -/
theorem factorial_fourth (k : ℕ) (hk : 0 < k) {x : ℝ} (hx : 0 < x)
    (small : 4*(k:ℝ)^2 ≤ Real.log x) : ((k.factorial:ℝ)^4) ≤ x := by
  have pk : (0:ℝ) < k := by exact_mod_cast hk
  have pf : (0:ℝ) < k.factorial := by exact_mod_cast (Nat.factorial_pos k)
  have hfact : (k.factorial:ℝ) ≤ (k:ℝ)^k := by exact_mod_cast (Nat.factorial_le_pow k)
  have hlog := Real.log_le_log pf hfact
  rw [Real.log_pow] at hlog
  have h1 : Real.log (k:ℝ) ≤ k := by linarith [Real.log_le_sub_one_of_pos pk]
  have h2 := mul_le_mul_of_nonneg_left h1 pk.le
  apply (Real.log_le_log_iff (by positivity) hx).mp
  rw [Real.log_pow]
  norm_num
  nlinarith

theorem consequences {k : ℕ} {x : ℝ} (hk : 0 < k) (hx : 0 < x)
    (small : 4*(k:ℝ)^2 ≤ Real.log x) :
    ((k.factorial:ℝ)^2) ≤ Real.sqrt x ∧ ((k.factorial:ℝ)^4) ≤ x := by
  have h := factorial_fourth k hk hx small
  exact ⟨Real.le_sqrt_of_sq_le (by nlinarith),h⟩

#print axioms consequences
end Paper01.GapRationalScale
