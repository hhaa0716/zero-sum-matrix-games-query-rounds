import FrontStageRandom
import FrontGridProbability

/-! Four empirical payoff vectors for a previously selected pair of strategies.
Each finite list has the correct with-replacement law. One fresh uniform seed
may even be shared by the four lists, since their joint bound is a union bound. -/
namespace Paper01.GapCertSampling

open Finset MeasureTheory ProbabilityTheory Upper Upper.IntervalSolver
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} [NeZero n]

def count (n : ℕ) (τ δ : ℝ) : ℕ := DrawCounts.empiricalDraws n τ (δ/4)

def sample (p : Mix (Fin n)) (τ δ : ℝ) (u : unitInterval) :
    Fin (count n τ δ) → Fin n := UniformBlocks.drawBlock _ p u

abbrev Board (n : ℕ) := Fin n → Fin n → ℝ

def Good (A : Fin 4 → Board n) (p : Fin 4 → Mix (Fin n)) (τ δ : ℝ)
    (u : unitInterval) : Prop := ∀ b i,
  |SamplingNet.empirical (A b i) (sample (p b) τ δ u) -
      ∑ j, (p b).val j * A b i j| ≤ τ

private theorem one (A : Board n) (p : Mix (Fin n)) {τ δ : ℝ}
    (bd : ∀ i j, A i j ∈ Set.Icc 0 1) (t : 0 < τ) (d : 0 < δ) (d1 : δ < 1) :
    let E := {u : unitInterval | ∀ i,
      |SamplingNet.empirical (A i) (sample p τ δ u) - ∑ j, p.val j * A i j| ≤ τ}
    MeasurableSet E ∧ 1-δ/4 ≤ (volume : Measure unitInterval).real E := by
  classical
  let μ := (volume : Measure unitInterval)
  let U := Fin (count n τ δ) → Fin n
  let bad := univ.filter (fun w : U => ∃ i,
    τ ≤ |SamplingNet.empirical (A i) w - ∑ j, p.val j * A i j|)
  let good := univ.filter (fun w : U => ∀ i,
    |SamplingNet.empirical (A i) w - ∑ j, p.val j * A i j| ≤ τ)
  let f := UniformBlocks.drawBlock (count n τ δ) p
  have m := (UniformBlocks.drawBlock_spec (count n τ δ) p).1
  have mgb : MeasurableSet (f ⁻¹' (good : Set U)) := m good.measurableSet
  have mb : MeasurableSet (f ⁻¹' (bad : Set U)) := m bad.measurableSet
  have eq : {u : unitInterval | ∀ i,
        |SamplingNet.empirical (A i) (sample p τ δ u) - ∑ j, p.val j * A i j| ≤ τ}
      = f ⁻¹' (good : Set U) := by
    ext u
    change (∀ i, |SamplingNet.empirical (A i) (f u) - ∑ j, p.val j * A i j| ≤ τ) ↔ f u ∈ good
    simp only [good,mem_filter,mem_univ,true_and]
  rw [eq]
  refine ⟨mgb,?_⟩
  have pp : μ.real (f ⁻¹' (bad : Set U)) ≤ δ/4 := by
    rw [UniformBlocks.block_event p bad]
    exact DrawApplications.empirical_payoffs p.val p.property.1 p.property.2 A bd t
      (by positivity) (by linarith)
  have sub : (f ⁻¹' (bad : Set U))ᶜ ⊆ f ⁻¹' (good : Set U) := by
    intro u h
    simp only [Set.mem_compl_iff,Set.mem_preimage,Finset.mem_coe, bad, mem_filter,
      mem_univ, true_and,not_exists,not_le] at h
    change f u ∈ good
    simp only [good,mem_filter,mem_univ,true_and]
    exact fun i => (h i).le
  have hh := measureReal_mono (μ:=μ) sub
  rw [measureReal_compl mb,probReal_univ] at hh
  linarith

/-- The coordinate tests may use completely different laws and payoff
matrices. All coordinates and all four tests succeed on the same seed. -/
theorem four (A : Fin 4 → Board n) (p : Fin 4 → Mix (Fin n))
    {τ δ : ℝ} (bd : ∀ b i j, A b i j ∈ Set.Icc 0 1)
    (t : 0 < τ) (d : 0 < δ) (d1 : δ < 1) :
    MeasurableSet {u : unitInterval | Good A p τ δ u} ∧
      1-δ ≤ (volume : Measure unitInterval).real {u | Good A p τ δ u} := by
  let E (b : Fin 4) := {u : unitInterval | ∀ i,
    |SamplingNet.empirical (A b i) (sample (p b) τ δ u) -
      ∑ j, (p b).val j * A b i j| ≤ τ}
  have h (b : Fin 4) := one (A b) (p b) (bd b) t d d1
  have eq : {u : unitInterval | Good A p τ δ u} = ⋂ b, E b := by
    ext; simp [E,Good]
  constructor
  · rw [eq]
    exact MeasurableSet.iInter (fun b => (h b).1)
  · have hh := FrontGridProbability.simultaneous (volume : Measure unitInterval) E
      (fun _ => δ/4) (fun b => (h b).1) (fun b => (h b).2)
    simpa [E,Good,show (4:ℝ)*(δ/4)=δ by ring] using hh

/-- Every distribution may depend on the full finite record and on the
matrix-dependent strategies already selected from it. Only the next
uniform seed must be fresh relative to that record. -/
theorem adaptiveFour {Ω H : Type*} [MeasurableSpace Ω] [Fintype H]
    [MeasurableSpace H] [MeasurableSingletonClass H]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hist : Ω → H) (seed : Ω → unitInterval)
    (hh : Measurable hist) (hs : Measurable seed) (law : μ.map seed = volume)
    (fresh : IndepFun hist seed μ)
    (A : H → Fin 4 → Board n) (p : H → Fin 4 → Mix (Fin n))
    {τ δ : ℝ} (bd : ∀ h b i j, A h b i j ∈ Set.Icc 0 1)
    (t : 0 < τ) (d : 0 < δ) (d1 : δ < 1) :
    let G := {ω | Good (A (hist ω)) (p (hist ω)) τ δ (seed ω)}
    MeasurableSet G ∧ 1-δ ≤ μ.real G := by
  let bad (h : H) := {u | Good (A h) (p h) τ δ u}ᶜ
  have oneh h := four (A h) (p h) (bd h) t d d1
  have mb h : MeasurableSet (bad h) := (oneh h).1.compl
  have allbad := AdaptiveSuccess.measurable_badAt hist seed bad hh hs mb
  have bd1 := AdaptiveSuccess.fresh_call μ hist seed bad δ hh mb fresh (fun h => by
    rw [Measure.real,← Measure.map_apply hs (mb h),law]
    change (volume : Measure unitInterval).real ({u | Good (A h) (p h) τ δ u}ᶜ) ≤ δ
    rw [measureReal_compl (oneh h).1,probReal_univ]
    linarith [(oneh h).2])
  have eg : {ω | Good (A (hist ω)) (p (hist ω)) τ δ (seed ω)} =
      (AdaptiveSuccess.badAt hist seed bad)ᶜ := by ext; simp [AdaptiveSuccess.badAt,bad]
  rw [eg]
  refine ⟨allbad.compl,?_⟩
  rw [measureReal_compl allbad,probReal_univ]
  linarith

end
end Paper01.GapCertSampling

#print axioms Paper01.GapCertSampling.four
#print axioms Paper01.GapCertSampling.adaptiveFour
