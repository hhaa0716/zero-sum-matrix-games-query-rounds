import U3Det
namespace Thin
open Real
noncomputable section
variable {p η H g l : ℝ} {x : State} {a : Bool} {t : ℕ}

theorem w_step (p η H : ℝ) (x : State) (g : ℝ) (z : Bool)
    (h : Valid p η H a t x) (hη : 0<η) (hη' : η≤1/4) (hg : |g|≤1) :
    (step p η H x g z).w ≤ x.w + η*g*(if x.on then x.w else 0) + 1 := by
  have hw := w_ge h
  simp only [step]
  by_cases ho : x.on=true
  · simp only [ho,if_true]
    have nn : 0 ≤ x.w*(1+η*g) := mul_nonneg (by linarith) (by nlinarith [(abs_le.mp hg).1])
    exact max_le (by linarith) (by linarith)
  simp only [if_neg ho,mul_zero,add_zero]
  linarith

theorem incr (hp : 0<p) (hp' : p≤1) (hl : 0<l) (hl' : l≤p/4) (hg : |g|≤1)
    (z : Bool) : |l*(estimate p g z-g)| ≤ 1/4 := by
  rw [abs_mul,abs_of_pos hl]
  exact (mul_le_mul_of_nonneg_left (err_abs hp hp' hg z) hl.le).trans
    (by rw [← mul_div_assoc,div_le_iff₀ hp];linarith)

theorem taylor {x : ℝ} (h : |x| ≤ 1/4) :
    exp x ≤ 1+x+x^2 := by
  linarith [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le (show |x| ≤ 1 by linarith))).2]

theorem mgf (hp : 0<p) (hp' : p≤1) (hl : 0<l) (hl' : l≤p/4) (hg : |g|≤1) :
    p*exp (l*(estimate p g true-g)) + (1-p)*exp (l*(estimate p g false-g)) ≤
      1+l^2/p := by
  apply (add_le_add
    (mul_le_mul_of_nonneg_left (taylor (incr hp hp' hl hl' hg true)) hp.le)
    (mul_le_mul_of_nonneg_left (taylor (incr hp hp' hl hl' hg false))
      (sub_nonneg.mpr hp'))).trans
  simp only [estimate,if_true,Bool.false_eq_true,if_false]
  have sq := pow_le_pow_left₀ (abs_nonneg _) hg 2
  rw [sq_abs,one_pow] at sq
  calc
    _ = 1 + l^2/p*((1-p)*g^2) := by field_simp;ring
    _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_right (by positivity)
      ((mul_le_of_le_one_right (sub_nonneg.mpr hp') sq).trans (by linarith)))

theorem reflected {y : ℝ} (hy : 0≤y)
    (hp : 0<p) (hp' : p≤1) (hl : 0<l) (hl' : l≤p/4) (hg : |g|≤1) :
    p*exp (l*max 0 (y+(estimate p g true-g))) +
      (1-p)*exp (l*max 0 (y+(estimate p g false-g))) ≤
    (1+l^2/p)*exp (l*y)+1/4 := by
  have bound (z : Bool) :
      exp (l*max 0 (y+(estimate p g z-g))) ≤
      exp (l*(estimate p g z-g))*exp (l*y)+1/4 := by
    rw [← Real.exp_add]
    by_cases pos : 0≤y+(estimate p g z-g)
    · rw [max_eq_right pos,show l*(y+(estimate p g z-g)) = l*(estimate p g z-g)+l*y by ring]
      linarith
    rw [max_eq_left (le_of_not_ge pos),mul_zero,Real.exp_zero]
    linarith [(abs_le.mp (incr hp hp' hl hl' hg z)).1,mul_nonneg hl.le hy,
      Real.add_one_le_exp (l*(estimate p g z-g)+l*y)]
  linarith only [mul_le_mul_of_nonneg_left (bound true) hp.le,
    mul_le_mul_of_nonneg_left (bound false) (sub_nonneg.mpr hp'),
    mul_le_mul_of_nonneg_right (mgf hp hp' hl hl' hg) (exp_pos (l*y)).le]

theorem factor (hp : 0<p) (l : ℝ) : 1+l^2/p ≤ exp (4*l^2/p) := by
  linarith [Real.add_one_le_exp (4*l^2/p),show 0≤l^2/p by positivity,
    show 4*l^2/p=4*(l^2/p) by ring]

theorem e_step (x : State) (hp : 0<p) (hp' : p≤1) (hl : 0<l) (hl' : l≤p/4) (hg : |g|≤1) :
    p*exp (l*(step p η H x g true).e)+(1-p)*exp (l*(step p η H x g false).e) ≤
      exp (4*l^2/p)*exp (l*x.e)+1 := by
  simp only [step]
  by_cases h : x.on=true
  · simp only [if_pos h]
    have e := Real.one_le_exp (show 0 ≤ 4*l^2/p by positivity)
    linarith [mul_le_mul_of_nonneg_right e (exp_pos (l*x.e)).le]
  simp only [if_neg h]
  have bound (z : Bool) : exp (l*max 0 (x.e+(estimate p g z-g))) ≤
      exp (l*(estimate p g z-g))*exp (l*x.e)+1 := by
    rw [← Real.exp_add]
    rcases le_total 0 (x.e+(estimate p g z-g)) with h | h
    · rw [max_eq_right h,show l*(x.e+(estimate p g z-g))=l*(estimate p g z-g)+l*x.e by ring]
      linarith
    rw [max_eq_left h,mul_zero,Real.exp_zero]
    linarith [exp_pos (l*(estimate p g z-g)+l*x.e)]
  linarith only [mul_le_mul_of_nonneg_left (bound true) hp.le,
    mul_le_mul_of_nonneg_left (bound false) (sub_nonneg.mpr hp'),
    mul_le_mul_of_nonneg_right ((mgf hp hp' hl hl' hg).trans (factor hp l)) (exp_pos (l*x.e)).le]

theorem d_step (x : State) (hp : 0<p) (hp' : p≤1) (hl : 0<l) (hl' : l≤p/4)
    (hg : |g|≤1) (h : Valid p η H a t x) :
    p*(exp (l*(step p η H x g true).d)-1)+(1-p)*(exp (l*(step p η H x g false).d)-1) ≤
      exp (4*l^2/p)*(exp (l*x.d)-1)+(if x.hot then 1 else 0) := by
  have nn := sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hl.le (d_nonneg h)))
  have non : 1 ≤ exp (4*l^2/p) := Real.one_le_exp (by positivity)
  by_cases hot : x.hot=true
  · by_cases on : x.on=true
    · simp only [step,hot,on,Bool.not_true,Bool.and_false,Bool.false_eq_true,if_false,if_true]
      linarith [mul_le_mul_of_nonneg_right non nn]
    have hg' : |-g|≤1 := by rwa [abs_neg]
    have hi := reflected (d_nonneg h) hp hp' hl hl' hg'
    have eg (z : Bool) : (step p η H x g z).d = max 0 (x.d+(estimate p (-g) z- -g)) := by
      have off : x.on=false := by simpa using on
      cases z <;> simp [step,hot,off,estimate]
      congr 1
      ring
    rw [eg,eg,if_pos hot]
    have small : l^2/p ≤ 1/16 := (div_le_iff₀ hp).mpr (by nlinarith)
    linarith only [hi,small,mul_le_mul_of_nonneg_right (factor hp l) nn]
  have cold : x.hot=false := by simpa using hot
  simp [step,cold,cold_zero h cold]
#print axioms w_step
#print axioms e_step
#print axioms d_step
end
end Thin