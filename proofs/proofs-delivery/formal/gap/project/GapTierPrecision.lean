import GapTierCost

/-! Finite numerical precision of the multiscale resource choices. -/
namespace Paper01.GapTierPrecision
open Paper01.GapTierCost
noncomputable section

/-- The per-layer support-function error is summable over all layers. -/
theorem cover_precision {n : ℕ} {c L K H t : ℝ}
    (hx : 0<x n) (hy : 0<y n) (hc : 0<c) (hH : 0<H) (hL : H≤L*y n)
    (hK : (64*c*L)^2 ≤ K) :
    c*Real.exp t*Real.sqrt (y n/(draws K t n:ℝ)) ≤ 1/(64*x n*H) := by
  let U := 64*c*Real.exp t*x n*H
  have hU : 0<U := by dsimp [U]; positivity
  have hcL : 0<L := by by_contra! h; nlinarith [mul_nonpos_of_nonpos_of_nonneg h hy.le]
  have hk : 0<K := lt_of_lt_of_le (by positivity) hK
  have hex : Real.exp (2*t) = Real.exp t ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have hfloor := Nat.le_ceil (K * Real.exp (2*t) * x n ^ 2 * y n ^ 3)
  change _ ≤ (draws K t n:ℝ) at hfloor
  have hd : 0 < (draws K t n:ℝ) := lt_of_lt_of_le (by positivity) hfloor
  have hs : U^2*y n ≤ (draws K t n:ℝ) := by
    apply le_trans _ hfloor
    dsimp [U]
    calc
      _ ≤ (64*c*Real.exp t*x n*(L*y n))^2*y n := by gcongr
      _ = (64*c*L)^2*Real.exp (2*t)*x n^2*y n^3 := by rw [hex]; ring
      _ ≤ _ := by gcongr
  have hrat : y n/(draws K t n:ℝ) ≤ (1/U)^2 := by
    rw [div_pow, one_pow, div_le_div_iff₀ hd (sq_pos_of_pos hU)]
    nlinarith only [hs]
  have hrt : Real.sqrt (y n/(draws K t n:ℝ)) ≤ 1/U := Real.sqrt_le_iff.mpr ⟨by positivity, hrat⟩
  calc
    _ ≤ c*Real.exp t*(1/U) := by gcongr
    _ = _ := by dsimp [U]; field_simp

/-- A square-root normalization by `B` in the horizon cancels the same
factor in the sample size. This conclusion is purely arithmetic. -/
theorem empirical_precision {x B T k a : ℝ} (hx : 0<x) (hB : 1≤B)
    (hT : x/B ≤ T) (hk : (2*a)^2*x^2*B ≤ k) (ha : 0<a)
    (u : ℝ) (hu : u≤x) :
    Real.sqrt ((x/T+Real.log 2+u/T)/(2*k)) ≤ 1/(a*x) := by
  have hb : 0<B := by linarith
  have ht : 0<T := lt_of_lt_of_le (by positivity) hT
  have hkp : 0<k := lt_of_lt_of_le (by positivity) hk
  have hxt : x/T ≤ B := (div_le_iff₀ ht).mpr (by simpa [mul_comm] using (div_le_iff₀ hb).mp hT)
  have hut : u/T ≤ B := (div_le_div_of_nonneg_right hu ht.le).trans hxt
  have hlog : Real.log 2 ≤ 2 := Real.log_le_self (by norm_num)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (4*B)*(a*x)^2 := by gcongr; linarith
    _ ≤ 1*(2*k) := by nlinarith only [hk, show 0≤(a*x)^2*B by positivity]

#print axioms cover_precision
#print axioms empirical_precision
end
end Paper01.GapTierPrecision
