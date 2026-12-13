import BaseT

namespace Matched.Center

/-- Numerical budget for removing the cutoff under either prior. -/
theorem charge_arith {n N : ℕ} {s r θ H x : ℝ}
    (scale : Scale θ r) (hs : 0<s) (hx : x=(n:ℝ)*s^2)
    (hw : 10^16 ≤ x) (hH : 0<H) (hnr : (n:ℝ)*r^2≤H)
    (hN : (N:ℝ) ≤ H/(10^20*s^2)) :
    4 / H * (258*s^2*N + (n:ℝ)*(8*n*(512*θ*(H/4+((n:ℝ)+1)*r^2)+32*r^2*n*θ^2)*
      (s^4/x^4+(s^2/x^4)*(10^4*s^2)))) ≤ 1/50 := by
  have x0 : 0 < x := lt_of_lt_of_le (by norm_num) hw
  have n1 : 1 ≤ (n:ℝ) := by
    by_cases hn : n = 0
    · simp [hn] at hx
      exact (x0.ne hx.symm).elim
    · exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have rH : r^2 ≤ H := (le_mul_of_one_le_left (sq_nonneg r) n1).trans hnr
  have θ0 := scale.pos
  have θ1 : θ ≤ 1 := scale.small.trans (by norm_num)
  have θ2 : θ^2 ≤ 1 := pow_le_one₀ θ0.le θ1
  have budget : 512*θ*(H/4+((n:ℝ)+1)*r^2)+32*r^2*n*θ^2 ≤ 2000*H := by
    have a : H/4+((n:ℝ)+1)*r^2 ≤ 3*H := by linarith only [hH,rH,hnr]
    have b : 32*r^2*n ≤ 32*H := by linarith only [hnr]
    calc
      _ ≤ 512*1*(3*H)+32*H*1 := by gcongr
      _ ≤ _ := by linarith only [hH]
  have small : 258*s^2*N ≤ H/1000 := by
    have a := (le_div_iff₀ (by positivity : 0 < 10^20*s^2)).mp hN
    linarith only [a,hH]
  have tail : (n:ℝ)*(8*n*(2000*H)*(s^4/x^4+(s^2/x^4)*(10^4*s^2))) ≤ H/1000 := by
    calc
      _ = H * 160016000 / x^2 := by
        have e : x^2 = (n:ℝ)^2 * s^4 := by rw [hx]; ring
        field_simp
        rw [e]
        ring
      _ ≤ H/1000 := by
        rw [div_le_iff₀ (by positivity : 0 < x^2)]
        have x2 := pow_le_pow_left₀ (by norm_num) hw 2
        linarith only [mul_le_mul_of_nonneg_left x2 hH.le,hH]
  have both : 4 / H * (H/1000 + H/1000) ≤ 1/50 := by
    field_simp
    norm_num
  refine le_trans ?_ both
  refine mul_le_mul_of_nonneg_left (add_le_add small ?_) (by positivity)
  refine le_trans ?_ tail
  gcongr

#print axioms charge_arith
end Matched.Center