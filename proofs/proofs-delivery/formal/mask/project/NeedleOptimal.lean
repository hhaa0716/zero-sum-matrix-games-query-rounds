import NeedleWingMain

/-! The first-batch expected-cost optimum with arbitrary private tapes.
Both directions use the same hidden-input promise, value and original
per-input performance predicate. -/
namespace Paper01.NeedleOptimal
open GapMaskLocalValueMain GapMaskLocalValueBoard NeedleWingMain MeasureTheory Adaptive
open Upper.SparseMatching
open scoped Classical
noncomputable section
universe u
variable {n H : ℕ}

def Achieves {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) (L : Layout n H)
    (η q : ℝ) : Prop :=
  ∃ (ask : Ω → Rule (NeedleSharp.Cell n) ℚ) (out : Ω → Transcript (NeedleSharp.Cell n) ℚ → ℝ),
    ∀ A : NeedleSharp.Board n, hard L A →
      Performance μ ask 1 (Function.curry A) q (success L η ask out A)

theorem upper (L : Layout n H) (η : ℝ) (hη : 0 ≤ η) :
    Achieves NeedleSharp.law L η ((wingSize L:ℝ)/3) := by
  refine ⟨test L,report L,?_⟩
  rintro A ⟨z,hz,hs⟩
  have loc : z.1 ∈ L.P 0 ∧ z.2 ∉ core L := by simpa [wing,core] using hz
  have perf := (expected_upper L z.1 z.2 loc.1 loc.2 A hs.symm).1
  refine ⟨perf.mcost,perf.icost,perf.cost,(Set.toFinite _).measurableSet,perf.win.trans ?_⟩
  refine measureReal_mono (μ:=NeedleSharp.law) ?_ (measure_ne_top _ _)
  intro w eq
  change report L w (NeedleSharp.tr (rows L) (cols L) A w) = value L A at eq
  change |report L w (NeedleSharp.tr (rows L) (cols L) A w) - value L A| ≤ η
  simpa only [eq, sub_self,abs_zero] using hη

theorem lower (L : Layout n H) (existsInput : (wing L).Nonempty) (η q : ℝ)
    (sep : 2*η < beta L) {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (works : Achieves μ L η q) : (wingSize L:ℝ)/3 ≤ q := by
  obtain ⟨ask,out,perf⟩ := works
  obtain ⟨z,hz⟩ := existsInput
  let A := strong (core L) z.1
  have hp := perf A ⟨z,hz,Or.inr rfl⟩
  have count (w : Ω) : queryCount (ValueQueryModel.observe ask 1 (Function.curry A) w) =
      (ask w 0 []).length := by simp [ValueQueryModel.observe,run,queryCount]
  have bound := family_expected L μ η sep ask out
    (fun B h => ⟨(perf B h).mwin,(perf B h).win⟩)
    (fun w => (queryCount (ValueQueryModel.observe ask 1 (Function.curry A) w):ℝ))
    hp.icost (fun w => by rw [count])
  exact bound.trans hp.cost

theorem optimal (L : Layout n H) (existsInput : (wing L).Nonempty) (η : ℝ)
    (hη : 0 ≤ η) (sep : 2*η < beta L) :
    Achieves NeedleSharp.law L η ((wingSize L:ℝ)/3) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (q : ℝ),
        Achieves μ L η q → (wingSize L:ℝ)/3 ≤ q := by
  exact ⟨upper L η hη, fun _ _ μ _ q => lower L existsInput η q sep μ⟩

#print axioms optimal
end
end Paper01.NeedleOptimal
