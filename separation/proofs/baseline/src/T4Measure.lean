import T4Draw
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.ProbabilityMassFunction.Integrals

namespace Bandit
open Batch2 Real Finset
noncomputable section
variable {n : ℕ} [NeZero n]

open MeasureTheory
variable {I : Type} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
variable {q : I → ℝ}
def coins (h : Prob q) := PMF.ofFintype (fun i => ENNReal.ofReal (q i))
  (by rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => h.1 i),h.2];simp)
theorem chance (h : Prob q) (S : Set I) (f : I → ℝ) (e : E q f ≤ 1/3)
    (hf : ∀ i, S.indicator (fun _ => (1:ℝ)) i = 1-f i) :
    2/3 ≤ (coins h).toMeasure.real S := by
  have a : (∫ i, S.indicator (fun _ => (1:ℝ)) i ∂(coins h).toMeasure) = (coins h).toMeasure.real S := integral_indicator_one (Set.toFinite S).measurableSet
  have b : (coins h).toMeasure.real S = E q (fun i => 1-f i) := by
    rw [← a,show S.indicator (fun _ => (1:ℝ)) = (fun i => 1-f i) from funext hf]
    simp [PMF.integral_eq_sum,coins,E,ENNReal.toReal_ofReal,h.1]
  rw [b,E_sub,E_const h]
  linarith

#print axioms chance
end
end Bandit

