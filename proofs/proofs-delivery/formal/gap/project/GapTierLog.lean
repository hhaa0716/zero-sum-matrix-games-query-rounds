import GapTierCost

namespace Paper01.GapTierCost
noncomputable section

/-- The coefficient is independent of the leading sample-size constant `K`.
Only the permissible starting dimension changes when `K` is increased. -/
theorem log_pool {n : ℕ} {t K : ℝ} (ht : 0≤t) (hK : 1≤K) (hx : 1≤x n)
    (hy : 1≤y n) (hsize : Real.log (4*K) ≤ y n) :
    Real.log (2*(draws K t n:ℝ)) ≤ 6*(t + y n) := by
  have h0 : 0<K := by linarith
  have hx' : 0<x n := by linarith
  have hy' : 0<y n := by linarith
  have hev : 1≤Real.exp (2*t) := Real.one_le_exp (by linarith)
  have hV : 1≤K*Real.exp (2*t)*x n^2*y n^3 := by bound
  have hN := Nat.ceil_lt_add_one (le_trans zero_le_one hV)
  have hl := Nat.le_ceil (K*Real.exp (2*t)*x n^2*y n^3)
  change (draws K t n:ℝ) < _ at hN
  change _ ≤ (draws K t n:ℝ) at hl
  have hd : 0<(draws K t n:ℝ) := by linarith
  have harg : 2*(draws K t n:ℝ) ≤ (4*K)*Real.exp (2*t)*x n^2*y n^3 := by linarith
  calc
    _ ≤ Real.log ((4*K)*Real.exp (2*t)*x n^2*y n^3) := Real.log_le_log (by positivity) harg
    _ = Real.log (4*K) + 2*t + 2*y n + 3*Real.log (y n) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_exp, Real.log_pow, Real.log_pow]; unfold y; norm_num
    _ ≤ _ := by linarith [Real.log_le_self hy'.le]

#print axioms log_pool
end
end Paper01.GapTierCost
