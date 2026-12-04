import DiagParams

/-! Public diagonal parameters satisfy the two-scale test and fine window
accuracy uniformly once the logarithm of the dimension exceeds one. -/
namespace Paper01.DiagParams
noncomputable section

variable {n : ℕ}

theorem s_pos (hL : 1 < L n) : 0 < s n :=
  one_div_pos.mpr (by linarith)

theorem s_le_one (hL : 1 < L n) : s n ≤ 1 := by
  unfold s
  exact (div_le_iff₀ (by linarith : 0<L n)).mpr (by linarith)

theorem coarse_pos (hL : 1 < L n) : 0 < coarse n :=
  one_div_pos.mpr (Real.sqrt_pos.mpr (by linarith))

theorem coarse_le_one (hL : 1 < L n) : coarse n ≤ 1 := by
  have hs : 1 ≤ Real.sqrt (L n) := by
    simpa using Real.sqrt_le_sqrt hL.le
  unfold coarse
  exact (div_le_iff₀ (by linarith : 0 < Real.sqrt (L n))).mpr (by linarith)

theorem a_pos (hL : 1 < L n) : 0 < a n := by
  unfold a
  exact div_pos (Real.log_pos hL) (by linarith)

theorem a_le_quarter (hL : 1 < L n) : a n ≤ 1/4 := by
  unfold a
  have hl := Real.log_le_sub_one_of_pos (by linarith : 0<L n)
  apply (div_le_iff₀ (by linarith : 0<4*L n)).mpr
  linarith

theorem e_pos (hL : 1 < L n) : 0 < e n := div_pos (s_pos hL) (by norm_num)
theorem delta_pos (hL : 1 < L n) : 0 < delta n := div_pos (e_pos hL) (by norm_num)

theorem intervals_pos (hL : 1 < L n) : 0 < intervals n := by
  apply Nat.ceil_pos.mpr
  exact div_pos (mul_pos (by norm_num) (coarse_pos hL)) (s_pos hL)

theorem precision (hL : 1 < L n) :
    coarse n / (intervals n : ℝ) + 2*e n ≤ s n := by
  have hs := s_pos hL
  have hM : 0 < (intervals n : ℝ) := by exact_mod_cast intervals_pos hL
  have hn : 2*coarse n ≤ (intervals n : ℝ) * s n :=
    (div_le_iff₀ hs).mp (Nat.le_ceil _)
  have hu : coarse n / (intervals n : ℝ) ≤ s n/2 :=
    (div_le_iff₀ hM).mpr (by nlinarith only [hn])
  unfold e
  linarith

def params (n : ℕ) [NeZero n] (hL : 1 < L n) : FrontHistPolicy.Params (d n) (k n) where
  e := e n
  bs := FrontTwoRate.small (a n) (e n)
  bl := FrontTwoRate.large (a n) (e n)
  hsmall := FrontUpperParameters.draws_pos ..
  hemp := FrontUpperParameters.empirical_pos n (delta_pos hL) (xi_pos n) (xi_lt_one n)
  hs := (FrontTwoRate.thresholds (a_pos hL) (e_pos hL)).1.le
  hl := (FrontTwoRate.thresholds (a_pos hL) (e_pos hL)).2.1.le

#print axioms precision
#print axioms params
end
end Paper01.DiagParams
