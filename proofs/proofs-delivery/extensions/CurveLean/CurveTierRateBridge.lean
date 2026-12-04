import GapTierTrial

/-! The rational pilot uses half of the coarse window as its precision.
Its pathwise costs and the complete fine-grid bill fit fixed multiples of
the rounded multiscale schedule. -/
namespace Paper01.CurveTierRateBridge
open Filter GapTierCost GapTierPilotScale GapTierTrial
noncomputable section

theorem eventually_scale :
    ∀ᶠ n : ℕ in atTop, 0 < x n ∧ 1 / x n ≤ width n / 2 ∧
      0 < error n ∧ error n < width n / 4 := by
  have hx := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hy := Real.tendsto_log_atTop.comp hx
  filter_upwards [hx.eventually_gt_atTop 0, hy.eventually_ge_atTop 4] with n hx' hy'
  change 0 < x n at hx'
  change 4 ≤ y n at hy'
  have hs : 2 ≤ Real.sqrt (y n) := Real.le_sqrt_of_sq_le (by nlinarith only [hy'])
  have h : 2 / x n ≤ width n := div_le_div_of_nonneg_right hs hx'.le
  rw [show 2 / x n = 2 * (1 / x n) by ring] at h
  have pos : 0 < 1 / x n := one_div_pos.mpr hx'
  unfold error
  exact ⟨hx',by linarith only [h],by positivity,by linarith only [h,pos]⟩

theorem pilot_caps {n R Q : ℕ} {K : ℝ} (f : WidthFacts n K)
    (hr : (R : ℝ) ≤ 4100 / (width n / 2))
    (hq : (Q : ℝ) ≤ 24600 * n * x n / (width n / 2)^2) :
    R ≤ 4 * steps K n ∧ Q ≤ 16 * coarsePaid K n := by
  have er : 4100 / (width n / 2) = 4 * (2050 / width n) := by ring
  have eq : 24600 * n * x n / (width n / 2)^2 =
      16 * (6150 * n * x n / (width n)^2) := by ring
  rw [er] at hr
  rw [eq] at hq
  constructor
  · exact_mod_cast hr.trans (mul_le_mul_of_nonneg_left f.pilotR (by norm_num))
  · exact_mod_cast hq.trans (mul_le_mul_of_nonneg_left f.pilotQ (by norm_num))

theorem combined_caps {n R Q : ℕ} {eps K : ℝ} [NeZero n] (S : Scheme n eps K)
    (f : WidthFacts n K) (hr : R ≤ 4 * steps K n) (hq : Q ≤ 16 * coarsePaid K n) :
    R + 2 * S.horizon ≤ 4 * rounds K n ∧
      Q + FineCost S ≤ 16 * rawPaid eps K n := by
  obtain ⟨r,q⟩ := raw_cap S f (le_refl (steps K n)) (le_refl (coarsePaid K n))
  unfold rounds at r ⊢
  omega

/-- Uniformly for all choices of pilot and fine schedule obeying their caps. -/
theorem rates (eps K : ℝ) (he : 0 < eps) (hK : 6150 ≤ K) :
    ∃ C L : ℝ, 0 < C ∧ 0 < L ∧ ∀ᶠ n : ℕ in atTop, ∀ R Q : ℕ,
      R ≤ 4 * rounds K n → Q ≤ 16 * rawPaid eps K n →
      (Q : ℝ) ≤ C * n * (Real.log n)^(3+eps) ∧
      (R : ℝ) ≤ L * (Real.log n / Real.sqrt (Real.log (Real.log n))) := by
  have hk : 1 ≤ K := by linarith
  obtain ⟨C,hC,hq⟩ := raw_schedule_rate eps K he hk
  obtain ⟨_,_,hr⟩ := schedule_rate eps K he hk
  refine ⟨16*C,24*K,by positivity,by linarith,?_⟩
  filter_upwards [hq,hr] with n q r
  intro R Q hR hQ
  have Hq : (Q : ℝ) ≤ 16 * (rawPaid eps K n : ℝ) := by exact_mod_cast hQ
  have Hr : (R : ℝ) ≤ 4 * (rounds K n : ℝ) := by exact_mod_cast hR
  constructor
  · linarith only [Hq,q.1]
  · linarith only [Hr,r.2]

/-- A dimension threshold absorbs the algorithm's constant into any fixed
positive public budget coefficient whenever the exponent has a strict gap. -/
theorem absorb (a b C c : ℝ) (hab : a < b) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, C*n*(Real.log n)^a ≤ c*n*(Real.log n)^b := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hp := (tendsto_rpow_atTop (sub_pos.mpr hab)).comp hlog
  filter_upwards [hlog.eventually_gt_atTop 0,hp.eventually_ge_atTop (C/c)] with n hx hratio
  change 0 < Real.log (n:ℝ) at hx
  change C/c ≤ (Real.log n)^(b-a) at hratio
  have sz := (div_le_iff₀ hc).mp hratio
  calc
    _ ≤ ((Real.log n)^(b-a)*c)*n*(Real.log n)^a := by
      gcongr
    _ = c*n*((Real.log n)^(b-a)*(Real.log n)^a) := by ring
    _ = _ := by rw [← Real.rpow_add hx, sub_add_cancel]

#print axioms rates
#print axioms absorb
end
end Paper01.CurveTierRateBridge
