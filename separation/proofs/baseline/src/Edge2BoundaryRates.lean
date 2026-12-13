import Edge2StairNumeric

namespace Edge2.Coarse.Stair.Boundary
open Real Filter
noncomputable section
def rates (w : ℝ) : Rates := ⟨w,1-w,w,w⟩
theorem valid {w : ℝ} (h : 0<w) (hw : w ≤ 1/16) : OK (rates w) := by
  constructor
  · constructor <;> dsimp [rates] <;> linarith
  · constructor <;> dsimp [rates] <;> linarith
  · dsimp [rates];linarith
  · exact h
  · exact h
  · simp only [threshold,rates];linarith

theorem rateBound {w z : ℝ} (hw : 0<w) (hw' : w ≤ 1/16) (hz : 2 ≤ z)
    (hzw : 2 ≤ z*w) (hl : 1 ≤ log z) :
    tension (rates w) ≤ 6*log z := by
  let r := rates w
  have hr : OK r := valid hw hw'
  have q : 0 < r.q := hr.hq.1
  have pz : 0 < z := by linarith
  have hD : drift r ≤ z^2 := by
    have bound (b : Bool) : invFactor r r.q b ≤ z/2 := by
      apply (div_le_iff₀ (atompos hr.hq b)).mpr
      cases b <;> dsimp [r,rates,atom] <;> norm_num <;> nlinarith
    have pt (b : Bool) : invFactor r r.q b ^ 2 ≤ (z/2)^2 :=
      pow_le_pow_left₀ (div_nonneg (atompos hr.hp _).le (atompos hr.hq _).le) (bound b) 2
    have hd := atomDist ⟨hr.hq.1.le,hr.hq.2.le⟩
    have e := hd.mono pt
    rw [hd.const] at e
    unfold drift
    nlinarith
  have hd1 := driftOne hr
  have h1 := log_le_log (show 0 < drift r by linarith) hD
  rw [Real.log_pow] at h1
  push_cast at h1
  have e : 1/z ≤ decay r := by
    rw [div_le_iff₀ pz]
    have q1 : 1/2 ≤ r.q := by dsimp [r,rates];linarith
    have eq : decay r = r.q*w := by simp [decay,r,rates]
    rw [eq]
    linarith only [mul_le_mul_of_nonneg_left q1 (show 0 ≤ z*w by positivity),hzw]
  have e' : 1/z ≤ r.p := (div_le_iff₀ pz).mpr (by change 1 ≤ w*z;linarith)
  have h2 := log_le_log (by positivity) e
  have h3 := log_le_log (by positivity) e'
  rw [one_div,Real.log_inv] at h2 h3
  change tension r ≤ _
  rw [tension,abs_of_nonneg (log_nonneg hd1),abs_of_nonpos (log_nonpos hr.hp.1.le hr.hp.2.le),
    abs_of_nonpos (log_nonpos (decayOk hr).1.le (decayOk hr).2.le)]
  linarith

theorem growth4 : ∀ᶠ t : ℝ in atTop, 200000*t^3 ≤ exp (t/2) := by
  filter_upwards [eventually_ge_atTop (1000000000:ℝ)] with t ht
  have hp : 0 < t := by linarith
  have h : t/8 ≤ exp (t/8) := by linarith [add_one_le_exp (t/8)]
  have e := pow_le_pow_left₀ (by positivity) h 4
  rw [← exp_nat_mul,show (↑(4:ℕ):ℝ)*(t/8)=t/2 by push_cast;ring] at e
  linarith only [e,mul_le_mul_of_nonneg_right ht (show 0 ≤ t^3 by positivity),
    show 0 ≤ t^3 by positivity]

theorem logsLe (j : ℕ) : ∀ᶠ t : ℝ in atTop, logN j t ≤ t := by
  induction j with
  | zero => exact Filter.Eventually.of_forall fun _ => le_rfl
  | succ j ih =>
    filter_upwards [tendsto_log_atTop.eventually ih,eventually_ge_atTop (1:ℝ)] with t h ht
    exact h.trans (by linarith [log_le_sub_one_of_pos (show 0 < t by linarith)])

theorem scaleLarge : Tendsto (fun z : ℝ => √(z/log z)) atTop atTop := by
  have lim : Tendsto (fun z : ℝ => z / log z) atTop atTop := by
    apply tendsto_atTop.2
    intro x
    filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop (4*|x|)),
      tendsto_log_atTop.eventually (eventually_ge_atTop 1),eventually_ge_atTop (1:ℝ)]
      with z he hl hz
    have h : log z/2 ≤ exp (log z/2) := by linarith [add_one_le_exp (log z/2)]
    have e := pow_le_pow_left₀ (by linarith) h 2
    rw [sq, sq (exp _),← exp_add,add_halves,exp_log (by linarith)] at e
    rw [le_div_iff₀ (by linarith)]
    nlinarith [le_abs_self x]
  exact Real.tendsto_sqrt_atTop.comp lim
#print axioms scaleLarge
#print axioms rateBound
end
end Edge2.Coarse.Stair.Boundary