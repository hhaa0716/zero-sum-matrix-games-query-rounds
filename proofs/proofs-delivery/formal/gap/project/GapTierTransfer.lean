import GapTierCompose
import GapTightPilot
import DiagonalValueMain

/-! This transfer makes its single remaining input explicit: the finite
per-threshold certificate for the specified multiscale sampling rule. -/
namespace Paper01.GapTierTransfer
open Filter MeasureTheory BinaryReduction.WholeWindow
open GapTierCost GapTierPilotScale GapTierTrial
noncomputable section

def Trials (eps K : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∃ S : Scheme n eps K, Reliable S

theorem upper_of_trials (eps K : ℝ) (he : 0 < eps) (hK : 6150 ≤ K) (trials : Trials eps K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∃ R Q : ℕ,
      TightActualBinary.Available n (1/Real.log n) R Q ∧
      (Q:ℝ) ≤ C*n*(Real.log n)^(3+eps) ∧
      (R:ℝ) ≤ 6*K*(Real.log n / Real.sqrt (Real.log (Real.log n))) := by
  have Kpos : 1 ≤ K := by linarith
  obtain ⟨C,hC,caps⟩ := raw_schedule_rate eps K he Kpos
  obtain ⟨_,_,speed⟩ := schedule_rate eps K he Kpos
  refine ⟨C,hC,?_⟩
  have limit := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [trials, caps, speed, eventually_facts K hK, GapTightPilot.uniform,
    limit.eventually_gt_atTop (0:ℝ)] with n tests cap horizon f coarse hx
  intro _
  obtain ⟨S, works⟩ := tests
  obtain ⟨R,Q,pilots,pr,pq⟩ := coarse (width n) f.pos f.le_one
  obtain ⟨P⟩ := pilots
  have rcap : R ≤ steps K n := by exact_mod_cast pr.trans f.pilotR
  have qcap : Q ≤ coarsePaid K n := by exact_mod_cast (pq.trans (min_le_right _ _)).trans f.pilotQ
  have bounds := raw_cap S f rcap qcap
  refine ⟨R+2*S.horizon,Q+FineCost S,?_,?_,?_⟩
  · exact ⟨P.Ω × GapTierWindow.Tape S.horizon, inferInstance,
      P.μ.prod (GapTierWindow.law S.horizon), inferInstance,
      GapTierCompose.finite f hx P S works⟩
  · have castBound : ((Q + FineCost S : ℕ) : ℝ) ≤ (rawPaid eps K n : ℝ) := by
      exact_mod_cast bounds.2
    exact castBound.trans cap.1
  · have castBound : ((R + 2*S.horizon : ℕ) : ℝ) ≤ (rounds K n : ℝ) := by
      exact_mod_cast bounds.1
    exact castBound.trans horizon.2

universe u
/-- The established binary lower bound suffices throughout the endpoint
neighbourhood. The quantification allows any fixed positive budget constant. -/
theorem lower (eps C : ℝ) (he : eps ≤ 4) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (R : ℕ)
      {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (q : ℝ), q ≤ C * n * (Real.log n) ^ (3+eps) →
      HasAlgorithm (n:=n) μ .binary .value (1 / Real.log n) R q →
      Real.log n / (64 * Real.sqrt (Real.log (Real.log n))) < R := by
  have limit := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [DiagonalValueMain.lower.{u} C, limit.eventually_ge_atTop (1:ℝ)] with n hard hx
  intro _ R Ω _ μ _ q cap alg
  have mono : (Real.log n) ^ (3+eps) ≤ (Real.log n)^7 := by
    rw [←Real.rpow_natCast]
    have exponent : 3 + eps ≤ (7:ℝ) := by linarith only [he]
    exact Real.rpow_le_rpow_of_exponent_le hx (by simpa using exponent)
  exact hard R μ q (cap.trans (mul_le_mul_of_nonneg_left mono (by positivity))) alg

#print axioms upper_of_trials
#print axioms lower
end
end Paper01.GapTierTransfer
