import AdaptiveSuccess
import SamplingWeights
import Mathlib.Probability.Kernel.Representation
import Mathlib.Analysis.Convex.StdSimplex

/-! A private, input-independent unit-uniform tape realizes all finite
with-replacement sampling blocks, including nonuniform strategies chosen
after observing a finite history. Every block is a deterministic measurable
function of the chosen strategy and the new unit-uniform seed. -/

namespace Paper01.Upper.UniformBlocks

open MeasureTheory ProbabilityTheory Paper01.SamplingHit Paper01.SamplingWeights
open Paper01.SamplingNet AdaptiveSuccess Finset
open scoped BigOperators unitInterval
noncomputable section

variable {A : Type*} [Fintype A] [MeasurableSpace A]
  [MeasurableSingletonClass A] [StandardBorelSpace A] [Nonempty A]

omit [MeasurableSpace A] [MeasurableSingletonClass A] [StandardBorelSpace A] [Nonempty A] in
def weightPMF (p : stdSimplex ℝ A) : PMF A :=
  PMF.ofFintype (fun a => ENNReal.ofReal (p.val a))
    (by rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => p.property.1 i), p.property.2]; simp)

def drawBlock (k : ℕ) (p : stdSimplex ℝ A) : unitInterval → Fin k → A :=
  (Measure.exists_measurable_map_eq (sampleLaw (weightPMF p).toMeasure k)).choose

omit [MeasurableSingletonClass A] in
theorem drawBlock_spec (k : ℕ) (p : stdSimplex ℝ A) :
    Measurable (drawBlock k p) ∧
      (volume : Measure unitInterval).map (drawBlock k p) = sampleLaw (weightPMF p).toMeasure k :=
  (Measure.exists_measurable_map_eq (sampleLaw (weightPMF p).toMeasure k)).choose_spec

theorem block_event {k : ℕ} (p : stdSimplex ℝ A) (S : Finset (Fin k → A)) :
    (volume : Measure unitInterval).real (drawBlock k p ⁻¹' (S : Set _)) =
      ∑ w ∈ S, drawWeight p.val w := by
  classical
  have atom (a : A) : (weightPMF p).toMeasure.real {a} = p.val a := by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact ENNReal.toReal_ofReal (p.property.1 a)
  have eq := exact_event_mass (weightPMF p).toMeasure S
  simp only [atom] at eq
  rw [← (drawBlock_spec k p).2, Measure.real, Measure.map_apply (drawBlock_spec k p).1
    S.measurableSet] at eq
  exact eq

omit [MeasurableSingletonClass A] in
/-- Joint measurability needs only the finite transcript space for the
current input. Its output may select arbitrary real probabilities. -/
theorem measurable_by_history {H : Type*} [Fintype H] [MeasurableSpace H]
    [MeasurableSingletonClass H] (k : ℕ) (p : H → stdSimplex ℝ A) :
    Measurable (fun z : H × unitInterval => drawBlock k (p z.1) z.2) := by
  intro S hS
  have eq : (fun z : H × unitInterval => drawBlock k (p z.1) z.2) ⁻¹' S =
      ⋃ h : H, Prod.fst ⁻¹' ({h} : Set H) ∩ Prod.snd ⁻¹' (drawBlock k (p h) ⁻¹' S) := by
    ext z
    simp
  rw [eq]
  exact MeasurableSet.iUnion (fun h => (measurable_fst (measurableSet_singleton h)).inter
    (measurable_snd ((drawBlock_spec k (p h)).1 hS)))

/-- A fresh unit-uniform seed may select any history's sampling block. The
fixed-history premise is precisely the sum of products verified for the
paper's empirical and simultaneous hitting events. -/
theorem adaptive_block {Ω H : Type*} [MeasurableSpace Ω] [Fintype H]
    [MeasurableSpace H] [MeasurableSingletonClass H] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hist : Ω → H) (seed : Ω → unitInterval)
    (hh : Measurable hist) (hseed : Measurable seed)
    (uniform : μ.map seed = volume) (ind : IndepFun hist seed μ)
    {k : ℕ} (p : H → stdSimplex ℝ A) (bad : H → Finset (Fin k → A)) (ε : ℝ)
    (bounds : ∀ h, ∑ w ∈ bad h, drawWeight (p h).val w ≤ ε) :
    μ.real {ω | drawBlock k (p (hist ω)) (seed ω) ∈ bad (hist ω)} ≤ ε := by
  let test h := drawBlock k (p h) ⁻¹' ((bad h : Finset _) : Set _)
  have hm h : MeasurableSet (test h) := (drawBlock_spec k (p h)).1 (bad h).measurableSet
  apply fresh_call μ hist seed test ε hh hm ind
  intro h
  have base := block_event (p h) (bad h)
  change (volume : Measure unitInterval).real (test h) = _ at base
  rw [← uniform, Measure.real, Measure.map_apply hseed (hm h)] at base
  exact le_trans base.le (bounds h)

#print axioms block_event
#print axioms adaptive_block

end
end Paper01.Upper.UniformBlocks
