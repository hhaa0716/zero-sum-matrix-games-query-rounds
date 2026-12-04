import Mathlib

/-! Explicit learning rates and accuracy for the endpoint promise. -/
namespace Paper01.GapEndMargin
noncomputable section

theorem log_scale {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10) :
    0 < Real.log (1+t) ∧
    Real.log (1+t) ≤ -Real.log (1-t) ∧
    -Real.log (1-t) ≤ (1+4*t)*Real.log (1+t) ∧
    t/(1+t) ≤ Real.log (1+t) ∧ -Real.log (1-t) ≤ t/(1-t) := by
  have hm : 0<1-t := by linarith
  have hp : 0<1+t := by linarith
  have em : t/(1-t) = (1-t)⁻¹-1 := by field_simp; ring
  have ep : t/(1+t) = 1-(1+t)⁻¹ := by field_simp; ring
  have hlo : t/(1+t) ≤ Real.log (1+t) := by
    rw [ep]; exact Real.one_sub_inv_le_log_of_pos hp
  have hup : -Real.log (1-t) ≤ t/(1-t) := by
    rw [em]
    linarith only [Real.one_sub_inv_le_log_of_pos hm]
  have hab : Real.log (1+t) ≤ -Real.log (1-t) := by
    linarith only [Real.log_le_sub_one_of_pos hm, Real.log_le_sub_one_of_pos hp]
  have hpoly : t/(1-t) ≤ (1+4*t)*(t/(1+t)) := by
    field_simp [hm.ne',hp.ne']
    nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 2-4*t by linarith)]
  exact ⟨Real.log_pos (by linarith), hab,
    hup.trans (hpoly.trans (mul_le_mul_of_nonneg_left hlo (by linarith))), hlo, hup⟩

/-- On the product-potential good event an actual empirical certificate
has gap at most 1/x. All comparison constants are uniform in d. -/
theorem accuracy {x d T lo hi v t a b W Z : ℝ}
    (hx : 1 ≤ x) (hd : 1 ≤ d) (hv : v ≤ d/x)
    (hT : 2048*d*x^2 ≤ T) (ht : t = 1/(100*d))
    (ha : a = -Real.log (1-t)) (hb : b = Real.log (1+t))
    (hl : lo ≤ v) (hr : -a*T*lo ≤ W)
    (hc : b*T*hi ≤ Z) (hz : W+Z ≤ Real.log 12+2*x) :
    hi-lo ≤ 1/x := by
  have dx : 0<d := by linarith
  have xx : 0<x := by linarith
  have tpos : 0<t := by rw [ht]; positivity
  have htd : t*(100*d)=1 := by rw [ht]; field_simp
  have hsmall : t≤1/10 := by nlinarith only [htd,mul_le_mul_of_nonneg_left hd tpos.le]
  obtain ⟨bp,hab,hm,low,_⟩ := log_scale tpos hsmall
  simp only [←hb,←ha] at bp hab hm low
  have low' := (div_le_iff₀ (show 0<1+t by linarith)).mp low
  have blow : 1 ≤ 110*d*b := by
    have bb := mul_le_mul_of_nonneg_right low' (by linarith : 0 ≤ 100*d)
    have cc := mul_le_mul_of_nonneg_right hsmall (by positivity : 0≤100*d*b)
    nlinarith only [htd,bb,cc]
  have tp : 0 < T := lt_of_lt_of_le (by positivity) hT
  have vctrl := (le_div_iff₀ xx).1 hv
  have realgap : b*T*(hi-lo) ≤ Real.log 12+2*x+(a-b)*T*v := by
    have h₁ := mul_le_mul_of_nonneg_left hl (mul_nonneg (sub_nonneg.mpr hab) tp.le)
    linarith only [hr,hc,hz,h₁]
  have times := (mul_le_mul_of_nonneg_right realgap xx.le)
  have hh := mul_le_mul_of_nonneg_left vctrl (mul_nonneg (sub_nonneg.mpr hab) tp.le)
  have hM := mul_le_mul_of_nonneg_right hm (mul_nonneg tp.le dx.le)
  have tdb : 4*t*b*T*d = b*T/25 := by
    linear_combination (b*T/25) * htd
  have heavy := mul_le_mul_of_nonneg_right hT bp.le
  have heavy' := mul_le_mul_of_nonneg_left blow (sq_nonneg x)
  have bound : Real.log 12 ≤ 11 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<12)]
  have can : (hi-lo)*x ≤ 1 := by
    apply (mul_le_mul_iff_right₀ (mul_pos bp tp)).1
    nlinarith only [times,hh,hM,tdb,heavy,heavy',
      mul_le_mul_of_nonneg_right bound xx.le,
      mul_le_mul_of_nonneg_right hx xx.le]
  exact (le_div_iff₀ xx).2 can

#print axioms log_scale
#print axioms accuracy
end
end Paper01.GapEndMargin
