import SamplingNet
import SamplingHit

/-! Concrete finite-law counterpart of the empirical concentration theorem,
with transcript probabilities represented by the same products used for hitting. -/

namespace Paper01.SamplingWeights
open ProbabilityTheory MeasureTheory Finset
open scoped BigOperators Classical
open Paper01.SamplingHit Paper01.SamplingNet

/-- In an iid product, the exact mass of a finite event is the sum of its
sample-tuple weights. This identifies the two presentations in Section 2. -/
theorem exact_event_mass {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    (μ : Measure A) [IsProbabilityMeasure μ] {k : ℕ} (S : Finset (Fin k → A)) :
    (sampleLaw μ k).real S = ∑ w ∈ S, ∏ t, μ.real {w t} := by
  rw [Measure.real, ← sum_measure_singleton, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  apply sum_congr rfl
  intro w _
  simp [sampleLaw, Measure.real, Measure.pi_singleton]

/-- Actual sampling failure probability for tuples drawn from a real mixed
strategy, simultaneously for all pure actions. -/
theorem finite_weight_tail {I A : Type*} [Fintype I] [Nonempty I] [Fintype A]
    (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) (ht : ∑ a, p a = 1)
    (f : I → A → ℝ) (lo w ε ξ : ℝ) (hw : 0 < w) (hε : 0 ≤ ε) (hξ : 0 < ξ)
    (hb : ∀ i a, f i a ∈ Set.Icc lo (lo+w)) {k : ℕ} (hk : 0 < k)
    (budget : w^2 * Real.log (2*(Fintype.card I:ℝ)/ξ) ≤ 2*k*ε^2) :
    ∑ ω ∈ univ.filter (fun ω : Fin k → A => ∃ i,
      ε ≤ |empirical (f i) ω - ∑ a, p a * f i a|), drawWeight p ω ≤ ξ := by
  classical
  let : MeasurableSpace A := ⊤
  have : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  let law := PMF.ofFintype (fun a => ENNReal.ofReal (p a))
    (by rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hp a), ht]; simp)
  let S := univ.filter (fun ω : Fin k → A => ∃ i,
      ε ≤ |empirical (f i) ω - ∑ a, p a * f i a|)
  change ∑ ω ∈ S, drawWeight p ω ≤ ξ
  have origin (a : A) : law.toMeasure.real {a} = p a := by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact ENNReal.toReal_ofReal (hp a)
  have event : (S : Set (Fin k → A)) =
      {ω | ∃ i, ε ≤ |empirical (f i) ω - ∫ x, f i x ∂law.toMeasure|} := by
    ext ω
    simp [S, PMF.integral_eq_sum, law, ENNReal.toReal_ofReal, hp]
  have mass := exact_event_mass law.toMeasure S
  simp only [origin] at mass
  unfold drawWeight
  rw [← mass, event]
  exact uniform_tail_of_log_budget law.toMeasure hk f (fun _ => measurable_of_finite _)
    lo w ε ξ hw hε hξ hb budget

#print axioms finite_weight_tail
end Paper01.SamplingWeights
