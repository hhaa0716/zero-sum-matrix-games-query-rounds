import BaseT

/-! A fourth-power cutoff pays a fourth-order error when a row pushes
the accumulated squared bias past the threshold. -/

namespace Matched.Center
noncomputable section
variable {H h m x r : ℝ}

theorem cut_nonneg (H h : ℝ) : 0 ≤ cut H h := by
  unfold cut
  positivity

theorem cut_le_one (hH : 0 < H) (hh : 0 ≤ h) : cut H h ≤ 1 := by
  have b : max (1-h/H) 0 ≤ 1 :=
    max_le (sub_le_self 1 (div_nonneg hh hH.le)) zero_le_one
  exact pow_le_one₀ (le_max_right _ _) b

theorem cut_zero (hH : 0 < H) (hh : H ≤ h) : cut H h = 0 := by
  have h1 := (one_le_div hH).mpr hh
  simp [cut,max_eq_right (sub_nonpos.mpr h1)]

theorem cut_loss (hH : 0 < H) (hh : 0 ≤ h) : 1-cut H h ≤ 4*h/H := by
  let t := max (1-h/H) 0
  have ht : 1 - t ≤ h/H := by linarith [show 1-h/H ≤ t from le_max_left _ _]
  have q : 0 ≤ t := le_max_right _ _
  have ht0 : 0 ≤ 1 - t := sub_nonneg.mpr
    (max_le (sub_le_self 1 (div_nonneg hh hH.le)) zero_le_one)
  have w := mul_nonneg (mul_nonneg ht0 ht0) (show 0 ≤ t^2 + 2*t + 3 by positivity)
  change 1 - t^4 ≤ _
  rw [mul_div_assoc]
  linarith

theorem cut_poly (hH : 0 < H) (hh : h ≤ H) (hm : 0 ≤ m) (hx : |x| ≤ r/2) :
    |cut H (h + m*x^2) - (1-(h+m*x^2)/H)^4| ≤ (m*r^2/H)^4 := by
  rcases le_total 0 (1-(h+m*x^2)/H) with hb|hb
  · rw [cut, max_eq_left hb, sub_self, abs_zero]
    positivity
  · rw [cut,max_eq_right hb, zero_pow (by decide : (4:ℕ) ≠ 0),zero_sub,abs_neg,
        abs_pow, abs_of_nonpos hb]
    have hx2 : x^2 ≤ r^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg x) (by linarith [abs_nonneg x]) 2
    apply pow_le_pow_left₀ (neg_nonneg.mpr hb) _ 4
    rw [neg_sub, sub_le_iff_le_add,div_le_iff₀ hH,add_mul,div_mul_cancel₀ _ hH.ne']
    linarith [mul_le_mul_of_nonneg_left hx2 hm]

#print axioms cut_loss
#print axioms cut_poly
end
end Matched.Center
