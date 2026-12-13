import VSepResults
import BaseT
import PriDefs

namespace Matched.Center
open Finset Real Posterior MeasureTheory
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {n : ℕ} [NeZero n] {s r θ R Q τ : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A bound on deterministic finite fresh-read trees suffices for arbitrary
private randomness, random horizons, and expected distinct query counts. -/
theorem sepConverse {L : ℕ} (P : Prior ι L s r θ ((n:ℝ)*s^2)) (H : Scale θ r)
    (le : τ ≤ s) (hs : 0<s) (hs1 : s ≤ 1) (hr : 16*s ≤ r)
    (wide : 10^16 ≤ (n:ℝ)*s^2)
    (mark : 1000000*log (2+n*s^2) ≤ (n:ℝ)*θ*s^2)
    (close : ∀ t : DT n, Ok ∅ ⌊R⌋₊ t →
      |(priorLaw n P.b P.weak θ).E (eval t) - (priorLaw n P.b P.strong θ).E (eval t)| ≤ 1/10)
    (alg : Estimator n μ τ Q) : R/20 ≤ Q := by
  have weak := sepWeak P.b P.weak H P.bound hs hs1 hr wide mark P.leakage
  have strong := sepStrong P.b P.strong H P.bound hs hs1 wide mark P.heavy
  have h := relaxed le _ _ hs weak strong close alg
  have hq : (1:ℝ)/10 ≤ price ⌊R⌋₊ * Q := by linarith only [h]
  unfold price at hq
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hq
  linarith only [hq, (Nat.lt_floor_add_one R)]

#print axioms sepConverse
end
end Matched.Center
