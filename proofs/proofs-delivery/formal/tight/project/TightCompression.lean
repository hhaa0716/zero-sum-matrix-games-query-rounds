import Mathlib

/-! Exact finite-randomness reduction for a finite input class. The private
seed distribution is compressed using the joint vector of success outcomes on
all inputs, once and for all, before the instance is supplied. -/
namespace Paper01.TightCompression
open MeasureTheory
open scoped Classical
noncomputable section
variable {Ω I : Type} [MeasurableSpace Ω] [Fintype I]

def signature (p : I → Ω → Prop) (z : Ω) : I → Bool := fun i => decide (p i z)

abbrev Seed (p : I → Ω → Prop) := Set.range (signature p)

def code (p : I → Ω → Prop) (z : Ω) : Seed p := ⟨signature p z,z,rfl⟩

def representative (p : I → Ω → Prop) (a : Seed p) : Ω := a.property.choose

omit [MeasurableSpace Ω] [Fintype I] in
theorem agrees (p : I → Ω → Prop) (z : Ω) (i : I) :
    p i (representative p (code p z)) ↔ p i z := by
  have h := congrFun ((code p z).property.choose_spec) i
  change decide (p i (representative p (code p z))) = decide (p i z) at h
  by_cases b : p i z <;> simp_all

omit [Fintype I] in
theorem code_measurable (p : I → Ω → Prop) (hp : ∀ i, MeasurableSet {z | p i z}) :
    Measurable (code p) := by
  apply Measurable.subtype_mk
  apply measurable_pi_lambda
  intro i
  apply measurable_to_bool
  simpa [Set.preimage,signature] using hp i

def law (μ : Measure Ω) (p : I → Ω → Prop) : Measure (Seed p) := μ.map (code p)

instance law_prob (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : I → Ω → Prop) [Fact (∀ i, MeasurableSet {z | p i z})] :
    IsProbabilityMeasure (law μ p) := Measure.isProbabilityMeasure_map (code_measurable p Fact.out).aemeasurable

theorem preserve (μ : Measure Ω) (p : I → Ω → Prop) (hp : ∀ i, MeasurableSet {z | p i z}) (i : I) :
    (law μ p).real {a | p i (representative p a)} = μ.real {z | p i z} := by
  have hm : MeasurableSet {a : Seed p | p i (representative p a)} := (Set.toFinite _).measurableSet
  unfold law Measure.real
  rw [Measure.map_apply (code_measurable p hp) hm]
  congr 2
  ext z
  exact agrees p z i

end
end Paper01.TightCompression
