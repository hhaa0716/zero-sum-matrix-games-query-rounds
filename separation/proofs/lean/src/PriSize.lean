import PriOuter

namespace Pri
open Real
noncomputable section

theorem radii {L : ℕ} {D s r : ℝ} (hbig : 10^6 ≤ D) (hd : D ≤ (L:ℝ))
    (hs : 0 < s) (hr : exp 12000 * L / D * s ≤ r) :
    ∃ v : ℝ, 0 < v ∧ v ≤ 1 ∧ (L:ℝ)*v ≤ D/1000 ∧
      s*16 ≤ r/2 ∧ s*(10*exp 8000/v) ≤ r/2 := by
  have hD : 0 < D := by linarith
  have hL : 0 < (L:ℝ) := lt_of_lt_of_le hD hd
  let v := D / (1000*(L:ℝ))
  have hv : 0 < v := by unfold v; positivity
  have hv1 : v ≤ 1 := (div_le_one (by positivity : 0 < 1000*(L:ℝ))).mpr (by linarith)
  have hLv : (L:ℝ)*v = D/1000 := by unfold v; field_simp
  refine ⟨v,hv,hv1,hLv.le,?_,?_⟩
  · have e := mul_le_mul_of_nonneg_right (add_one_le_exp 12000) hL.le
    have : (32:ℝ) ≤ exp 12000 * L / D := (le_div_iff₀ hD).mpr (by linarith)
    linarith [mul_le_mul_of_nonneg_right this hs.le]
  · have e : 20000 ≤ exp 4000 := by
      rw [show (4000:ℝ)=2000+2000 by norm_num,exp_add]
      nlinarith [add_one_le_exp 2000]
    have e' : 20000*exp 8000 ≤ exp 12000 := by
      rw [show (12000:ℝ)=4000+8000 by norm_num,exp_add]
      exact mul_le_mul_of_nonneg_right e (exp_pos _).le
    have e'' : 2*(10*exp 8000/v) ≤ exp 12000*L/D := by
      unfold v
      field_simp
      linarith
    linarith only [mul_le_mul_of_nonneg_right e'' hs.le, hr]

theorem scalar {D x : ℝ} (hx : 0 < x) (hD : D = log (2+x)) (hbig : 10^6 ≤ D) :
    1000000 * D / x ≤ exp (-D/10) := by
  have h : 0 < D := by linarith
  let y := exp (D/4)
  have py : 0 < y := exp_pos _
  have e : D/4+1 ≤ y := add_one_le_exp _
  have y4 : (y^2)^2 = 2+x := by
    unfold y
    rw [sq,sq,← exp_add,← exp_add,show D/4+D/4+(D/4+D/4)=D by ring,hD,exp_log (by positivity)]
  have b : 4000001 ≤ y^2 := by nlinarith
  have c : 4000000*y^2 ≤ x := by nlinarith only [y4,b,sq_nonneg (y^2-4000001)]
  refine le_trans (b := 1/y) ?_ ?_
  · rw [div_le_div_iff₀ hx py]
    linarith only [mul_le_mul_of_nonneg_right e py.le,c,py]
  · rw [one_div,show (y:ℝ) = exp (D/4) by rfl,← exp_neg]
    exact exp_le_exp.mpr (by linarith)

#print axioms radii
#print axioms scalar
end
end Pri
