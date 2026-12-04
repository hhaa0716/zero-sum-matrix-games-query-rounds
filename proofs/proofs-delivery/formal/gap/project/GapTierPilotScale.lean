import GapTierCost
import TightValueMain

/-! The pilot and grid on the inverse-logarithmic precision curve. The
coarse estimator is binary; the arithmetic bounds also account for a
constant number of parallel pilot repetitions. -/
namespace Paper01.GapTierPilotScale
open Filter GapTierCost
noncomputable section

def width (n : ℕ) : ℝ := Real.sqrt (y n)/x n
def mesh (n : ℕ) : ℕ := ⌈2*width n/(1/x n)⌉₊

structure WidthFacts (n : ℕ) (K : ℝ) : Prop where
  pos : 0 < width n
  le_one : width n ≤ 1
  mesh_pos : 0 < mesh n
  mesh_cap : mesh n + 1 ≤ thresholds K n
  precision : width n/(mesh n:ℝ) + 2*(1/x n/4) ≤ 1/x n
  pilotR : 2050/width n ≤ (steps K n:ℝ)
  pilotQ : 6150*n*x n/(width n)^2 ≤ (coarsePaid K n:ℝ)

theorem pilot_paid_scaled {n : ℕ} {K a : ℝ}
    (hx : 0 < x n) (hy : 0 < y n) (hK : a ≤ K) :
    a*n*x n/(width n)^2 ≤ (coarsePaid K n:ℝ) := by
  have eq : a*n*x n/(width n)^2 = a*n*(x n)^3/y n := by
    unfold width
    rw [div_pow, Real.sq_sqrt hy.le]
    field_simp
  apply eq.le.trans
  apply le_trans _ (Nat.le_ceil _)
  apply div_le_div_of_nonneg_right _ hy.le
  gcongr

theorem finite {n : ℕ} {K : ℝ} (hx : 1≤x n) (hy : 1≤y n)
    (hK : 6150≤K) : WidthFacts n K := by
  have hxp : 0 < x n := by linarith
  have hyp : 0 < y n := by linarith
  have hsp : 0 < Real.sqrt (y n) := Real.sqrt_pos.mpr hyp
  have hs1 : 1 ≤ Real.sqrt (y n) := Real.one_le_sqrt.mpr hy
  have hsy : Real.sqrt (y n) ≤ y n := by
    nlinarith only [Real.sq_sqrt hyp.le,
      mul_nonneg (sub_nonneg.mpr hs1) (Real.sqrt_nonneg (y n))]
  have hyx : y n ≤ x n := Real.log_le_self hxp.le
  have hw : 0 < width n := div_pos hsp hxp
  have hs : 0 < 1/x n := one_div_pos.mpr hxp
  have hm : 0 < mesh n := Nat.ceil_pos.mpr (div_pos (by positivity) hs)
  have hmR : 0 < (mesh n:ℝ) := by exact_mod_cast hm
  have raw : 2*width n/(1/x n) = 2*Real.sqrt (y n) := by unfold width; field_simp
  have enough : 2*width n ≤ (mesh n:ℝ) * (1/x n) :=
    (div_le_iff₀ hs).mp (Nat.le_ceil _)
  refine ⟨hw,(div_le_one hxp).mpr (hsy.trans hyx),hm,?_,?_,?_,
    pilot_paid_scaled hxp hyp hK⟩
  · have mt : ((mesh n:ℝ) + 1) ≤ K*Real.sqrt (y n) := by
      unfold mesh
      rw [raw]
      have sz := (Nat.ceil_lt_add_one (show 0≤2*Real.sqrt (y n) by positivity)).le
      have hk' : 4*Real.sqrt (y n) ≤ K*Real.sqrt (y n) := by gcongr; linarith
      linarith
    have cap : ((mesh n : ℝ) + 1) ≤ (thresholds K n:ℝ) := mt.trans (Nat.le_ceil _)
    exact_mod_cast cap
  · have hh : width n / (mesh n:ℝ) ≤ (1/x n)/2 :=
      (div_le_iff₀ hmR).mpr (by nlinarith only [enough])
    linarith only [hh]
  · have eq : 2050 / width n = 2050*(x n/Real.sqrt (y n)) := by unfold width; field_simp
    apply eq.le.trans
    apply le_trans _ (Nat.le_ceil _)
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem eventually_facts (K : ℝ) (hK : 6150≤K) :
    ∀ᶠ n : ℕ in atTop, WidthFacts n K := by
  have hx := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hy := Real.tendsto_log_atTop.comp hx
  filter_upwards [hx.eventually_ge_atTop 1,hy.eventually_ge_atTop 1] with n hn hm
  exact finite hn hm hK

/-- The existing all-precision binary estimator can be run at exactly
the pilot width, with caps bounded by the multiscale schedule. -/
theorem pilot_available (K : ℝ) (hK : 6150≤K) :
    ∀ᶠ n : ℕ in atTop, ∃ R Q : ℕ,
      TightValueMain.existsRun n (width n) R Q ∧ R ≤ steps K n ∧ Q ≤ coarsePaid K n := by
  filter_upwards [eventually_facts K hK, TightValueMain.uniform] with n f unif
  obtain ⟨R,Q,h,hr,hq⟩ := unif _ f.pos f.le_one
  refine ⟨R,Q,h,?_,?_⟩
  · exact_mod_cast hr.trans f.pilotR
  · exact_mod_cast (hq.trans (min_le_right _ _)).trans f.pilotQ

def rawPaid (eps K : ℝ) (n : ℕ) := coarsePaid K n +
  thresholds K n * steps K n * (2*n*small eps K n + (layers K n * large K n)^2 + 2*n*cut K n)

private theorem below_square (r C : ℝ) (hC : 0<C) :
    ∀ᶠ n : ℕ in atTop, C*(n:ℝ)*(Real.log n)^r < (n:ℝ)^2 := by
  have small := ((isLittleO_log_rpow_rpow_atTop r (show (0:ℝ)<1 by norm_num)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))).def (show 0 < 1/(2*C) by positivity)
  have lim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [small, eventually_ge_atTop 1, lim.eventually_ge_atTop 0] with n hs hn hx
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  change 0 ≤ Real.log (n:ℝ) at hx
  have hsmall : (Real.log n)^r ≤ 1/(2*C)*(n:ℝ) := by
    simpa only [Function.comp_apply, Real.rpow_one, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hx r), abs_of_nonneg hn0.le] using hs
  calc
    _ ≤ C*n*(1/(2*C)*(n:ℝ)) := by gcongr
    _ = (n:ℝ)^2/2 := by field_simp
    _ < _ := by nlinarith only [sq_pos_of_pos hn0]

/-- Eventually the uncapped sum itself satisfies the resource estimate.
The square cap may therefore be omitted in a transcript concatenation. -/
theorem raw_schedule_rate (eps K : ℝ) (he : 0<eps) (hK : 1≤K) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
      (rawPaid eps K n : ℝ) ≤ C*n*(Real.log n)^(3+eps) ∧ rawPaid eps K n < n^2 ∧
      paid eps K n = rawPaid eps K n := by
  obtain ⟨C,hC,h⟩ := schedule_rate eps K he hK
  refine ⟨C,hC,?_⟩
  filter_upwards [h,below_square (3+eps) C hC] with n cap lt
  have capped_lt : paid eps K n < n^2 := by exact_mod_cast cap.1.trans_lt lt
  change min (n^2) (rawPaid eps K n) < n^2 at capped_lt
  have raw_lt : rawPaid eps K n < n^2 := by
    by_contra! hlarge
    rw [min_eq_left hlarge] at capped_lt
    exact (lt_irrefl _ capped_lt)
  have e : paid eps K n = rawPaid eps K n := min_eq_right raw_lt.le
  exact ⟨e ▸ cap.1,raw_lt,e⟩

#print axioms pilot_available
#print axioms raw_schedule_rate
end
end Paper01.GapTierPilotScale
