import U3Trace
namespace Thin
open Real
noncomputable section
variable {p η H g : ℝ} {x : State} {a z : Bool} {t : ℕ}

theorem err_abs (hp : 0<p) (hp' : p≤1) (hg : |g|≤1) (z : Bool) :
    |estimate p g z-g| ≤ 1/p := by
  cases z
  · simp only [estimate,Bool.false_eq_true,if_false,zero_sub,abs_neg]
    exact hg.trans ((le_div_iff₀ hp).mpr (by linarith))
  simp only [estimate,if_true]
  rw [show g/p-g=(1/p-1)*g by ring,abs_mul,abs_of_nonneg
    (show 0≤1/p-1 from sub_nonneg.mpr ((le_div_iff₀ hp).mpr (by linarith)))]
  exact (mul_le_of_le_one_right (sub_nonneg.mpr ((le_div_iff₀ hp).mpr
    (by linarith))) hg).trans (by linarith)
theorem last_scan (hp : 0<p) (hp' : p≤1) (hg : |g|≤1) (hH : 0≤H) (can : 1≤p*H)
    (x : State) (η : ℝ) (z : Bool) : x.d ≤ (step p η H x g z).d + H := by
  have h : estimate p g z-g ≤ H :=
    ((abs_le.mp (err_abs hp hp' hg z)).2).trans ((div_le_iff₀ hp).mpr (by linarith))
  simp only [step]
  split
  · exact (show x.d ≤ (x.d-(estimate p g z-g))+H by linarith).trans
      (add_le_add (le_max_right ..) le_rfl)
  linarith

theorem log_lower (hη : 0<η) (hη' : η≤1/4) (hg : |g|≤1) :
    η*g - 2*η^2 ≤ log (1+η*g) := by
  have absx : |η*g| ≤ η := by
    rw [abs_mul,abs_of_pos hη]
    exact mul_le_of_le_one_right hη.le hg
  have low := (abs_le.mp absx).1
  have pos : 0 < 1+η*g := by linarith
  have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr pos)
  rw [log_inv] at hi
  have le : η*g-2*(η*g)^2 ≤ 1-(1+η*g)⁻¹ := by
    rw [le_sub_comm,← one_div,div_le_iff₀ pos]
    linarith only [mul_nonneg (sq_nonneg (η*g)) (show 0≤1+2*(η*g) by linarith)]
  have sqle := pow_le_pow_left₀ (abs_nonneg _) absx 2
  rw [sq_abs] at sqle
  linarith
theorem w_log (h : Valid p η H a t x) : 0 ≤ log x.w := log_nonneg (w_ge h)
theorem increase (h : Valid p η H a t x) (ho : x.on=true) (hη : 0<η)
    (hη' : η≤1/4) (hg : |g|≤1) (z : Bool) :
    log x.w + η*g - 2*η^2 ≤ log (step p η H x g z).w := by
  have pw : 0 < x.w := zero_lt_one.trans_le (w_ge h)
  have pi : 0<1+η*g := by nlinarith [(abs_le.mp hg).1]
  have le : x.w*(1+η*g) ≤ (step p η H x g z).w := by
    simp only [step,ho,if_true]
    exact le_max_right ..
  apply le_trans _ (Real.log_le_log (mul_pos pw pi) le)
  rw [Real.log_mul pw.ne' pi.ne']
  linarith [log_lower hη hη' hg]
theorem initial_le (h : Valid p η H true t x) (hη : 0<η) (hη' : η≤1/4) :
    η*x.b ≤ log x.w+2*η^2*t := by
  induction h with
  | init => simp [init]
  | @step t x g h hg z ih =>
    have e := increase h (on_initial h) hη hη' hg z
    have nn := w_log (valid_step h hg z)
    rw [b_next,mul_max_of_nonneg _ _ hη.le,mul_zero]
    apply max_le (add_nonneg nn (by positivity))
    push_cast
    linarith
theorem initial_bound (h : Valid p η H true t x) (hη : 0<η) (hη' : η≤1/4)
    (hw : x.w ≤ exp (η*(H-2*η*t))) : x.b ≤ H := by
  have pos := zero_lt_one.trans_le (w_ge h)
  have hi := Real.log_le_log pos hw
  rw [Real.log_exp] at hi
  exact (mul_le_mul_iff_right₀ hη).mp (by linarith [initial_le h hη hη'])

/-- The extra H pays for one estimation jump in the admission step. -/
theorem upper (h : Valid p η H a t x) (hp : 0<p) (hp' : p≤1)
    (hη : 0<η) (hη' : η≤1/4) (hH : 0≤H) (can : 1≤p*H) :
    η*(x.b-(4*H+2+x.d)) ≤ log x.w+2*η^2*t := by
  induction h with
  | init =>
    simp only [init,Nat.cast_zero,mul_zero,log_one,add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hη.le (by linarith)
  | @step t x g h hg z ih =>
    have next := valid_step h hg z
    have nn := add_nonneg (w_log next) (show 0≤2*η^2*((t+1:ℕ):ℝ) by positivity)
    by_cases on : x.on=true
    · have e := increase h on hη hη' hg z
      have ed : (step p η H x g z).d=x.d := by simp [step,on]
      rw [b_next,ed,← max_sub_sub_right,mul_max_of_nonneg _ _ hη.le]
      apply max_le (le_trans (mul_nonpos_of_nonneg_of_nonpos hη.le
        (by linarith [d_nonneg h])) nn)
      push_cast
      linarith
    have off : x.on=false := by simpa using on
    have d := last_scan hp hp' hg hH can x η z
    have b := dark_bound h hH off
    apply le_trans _ nn
    apply mul_nonpos_of_nonneg_of_nonpos hη.le
    apply sub_nonpos.mpr
    rw [b_next]
    exact max_le (by linarith [d_nonneg next]) (by linarith [(abs_le.mp hg).2])
theorem gain_bound (h : Valid p η H a t x) (hp : 0<p) (hp' : p≤1)
    (hη : 0<η) (hη' : η≤1/4) (hH : 0≤H) (can : 1≤p*H) (hd : x.d≤H)
    (hw : x.w ≤ exp (η*(H-2*η*t))) : x.total ≤6*H+4 := by
  have pos := zero_lt_one.trans_le (w_ge h)
  have hi := Real.log_le_log pos hw
  rw [Real.log_exp] at hi
  have b : x.b-(4*H+2+x.d) ≤ H := (mul_le_mul_iff_right₀ hη).mp
    (by linarith [upper h hp hp' hη hη' hH can])
  linarith [total_b h]
#print axioms initial_bound
#print axioms gain_bound
end
end Thin