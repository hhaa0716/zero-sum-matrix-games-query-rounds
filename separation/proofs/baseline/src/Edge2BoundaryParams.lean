import Edge2BoundaryRates
import Edge2BoundaryDepth

namespace Edge2.Coarse.Stair.Boundary
open Real Filter
noncomputable section

theorem scalar {a z : ℝ} (ha : 2 ≤ a) (hz : 2 ≤ z) (hl : 2 ≤ log z)
    (h : 4096*a^2 ≤ √(z/log z)) :
    ∃ (d : ℕ) (w v u : ℝ), 0 < d ∧ 0<w ∧ w ≤ 1/16 ∧
      2 ≤ z*w ∧ 0<u ∧ w+w+(1-1/a) ≤ u ∧ w/2 ≤ (1-w)*(1-v)-u ∧
      u < v/(8*d) + (a-1)*v ∧ 1024*d*log z ≤ z*w ∧
      √(z/log z)/(4096*a^2) ≤ d := by
  let x := √(z/log z)
  let w := 1/x
  let v := 1/a-4*w
  let u := w+w+(1-1/a)
  have pa : 0 < a := by linarith
  have pz : 0 < z := by linarith
  have pl : 0 < log z := by linarith
  have px : 0 < x := by unfold x;positivity
  have pw : 0 < w := by unfold w;positivity
  change 4096*a^2 ≤ x at h
  have hw : w ≤ 1/16 := (div_le_iff₀ px).mpr (by nlinarith)
  have aw : 8*a*w ≤ 1 := by
    unfold w
    rw [← mul_div_assoc,div_le_iff₀ px]
    nlinarith
  have eq : x^2 = z/log z := Real.sq_sqrt (by positivity)
  rw [eq_div_iff pl.ne'] at eq
  have zw : z*w = x*log z := by
    unfold w
    conv_lhs => lhs;rw [← eq]
    field_simp
  have wz : 2 ≤ z*w := by rw [zw];nlinarith
  have h4 : 4 ≤ x/(1024*a^2) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  obtain ⟨d,hd,lo,hi⟩ := floorHalf h4
  rw [div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)] at lo
  rw [le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)] at hi
  have dp : 0 < (d:ℝ) := by positivity
  have ai : a*(1/a) = 1 := by field_simp
  have pi : 1/a ≤ 1/2 := (div_le_iff₀ pa).mpr (by linarith)
  have pwv : 0 ≤ v := by
    unfold v
    apply (mul_le_mul_iff_right₀ pa).mp
    linarith
  have du : 1024*(d:ℝ) ≤ x := by
    nlinarith only [hi,mul_le_mul_of_nonneg_left (show 1 ≤ a^2 by nlinarith) dp.le,dp]
  refine ⟨d,w,v,u,hd,pw,hw,wz,by unfold u;linarith,le_rfl,?_,?_,?_,?_⟩
  · have e : v = 1/a-4*w := rfl
    unfold u
    linarith only [e,mul_nonneg pw.le pwv,pw]
  · have bound := mul_le_mul_of_nonneg_right hi pw.le
    rw [show x*w = 1 by unfold w;field_simp] at bound
    have eq1 : u-(a-1)*v=(4*a-2)*w := by unfold u v;field_simp;ring
    rw [← sub_lt_iff_lt_add,eq1,lt_div_iff₀ (by positivity)]
    apply (mul_lt_mul_iff_right₀ pa).mp
    unfold v
    linarith only [ai,bound,aw,show 0 ≤ a*w*d by positivity]
  · rw [zw]
    exact mul_le_mul_of_nonneg_right du pl.le
  · exact (div_le_iff₀ (by positivity)).mpr (by linarith)
#print axioms scalar
end
end Edge2.Coarse.Stair.Boundary