import RateScaleBase
import SharpExtend
namespace Matched.Center
open Real Filter MeasureTheory
noncomputable section
universe u
variable {n : ℕ} {s Q : ℝ}
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem ratioSmall {L : ℕ} {g z : ℝ} (hn : 100 ≤ (n:ℝ)) (hl : 40*log n ≤ (L:ℝ))
    (hg : g ≤ log n) (hz : (n:ℝ)*z ≤ 1/10000) :
    n * (64*(1/2:ℝ)^L * exp g + 2*z) ≤ 1/100 := by
  have pn : 0 < (n:ℝ) := by linarith
  have f := Posterior.Records.tail (n:=n) (by linarith) hl
  have k : 4/(n:ℝ)^3 ≤ 1/10000 := by
    apply (div_le_iff₀ (by positivity : 0 < (n:ℝ)^3)).mpr
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hn 3]
  have h := (exp_le_exp.mpr hg).trans (exp_log pn).le
  linarith only [f,k,hz,mul_le_mul_of_nonneg_left h
    (show 0 ≤ (n:ℝ)*(1/2:ℝ)^L by positivity)]

def midCoeff : ℝ := 1 / (80*10^32*rK^2)
theorem midPos : 0 < midCoeff := by unfold midCoeff rK;positivity
theorem midEq (hl : 1 ≤ log n) (hs : 0 < s) :
    midCoeff*((n:ℝ)/s^2)*(log (2+n*s^2)/log n) =
      (threshold n s/(10^20*s^2))/20 := by
  have hp : 0 < log n := by linarith
  have hd : 0 < log (2+n*s^2) := log_pos (by linarith [show 0 ≤ (n:ℝ)*s^2 by positivity])
  have pk : 0 < rK := by unfold rK;positivity
  unfold midCoeff threshold relU
  field_simp
  ring

theorem widePos : 1 ≤ wideCut := by unfold wideCut;linarith [exp_pos (10^6)]

def mainCoeff := min (midCoeff / wideCut) (1/10^69)
theorem mainPos : 0 < mainCoeff := by
  have := midPos
  have : 0 < wideCut := lt_of_lt_of_le zero_lt_one widePos
  unfold mainCoeff
  positivity

theorem eventuallyWide : ∀ᶠ n : ℕ in atTop, wideCut^2 ≤ (n:ℝ) :=
  (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop _)

#print axioms ratioSmall
#print axioms midEq
end
end Matched.Center
