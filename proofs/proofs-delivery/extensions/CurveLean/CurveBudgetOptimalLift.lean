import DiagAlgorithm

/-! The deterministic cost cap and the expected-cost success record use one
private tape. Transporting its probability law to a higher universe preserves
the reports and the paid transcript for every input and every tape. -/
namespace Paper01.CurveBudgetOptimal
open MeasureTheory Adaptive PathCollision ValueQueryModel BinaryReduction.WholeWindow
noncomputable section
universe u

def Pathwise (n : ℕ) [NeZero n] (D : InputClass) (t : Task) (s : ℝ) (R q : ℕ) : Prop :=
  ∃ (Ω : Type u) (m : MeasurableSpace Ω), letI := m
    ∃ μ : Measure Ω, IsProbabilityMeasure μ ∧
      DiagAlgorithm.HardAlgorithm (n:=n) μ D t s R q

theorem lift_pathwise {n R q : ℕ} [NeZero n] {D : InputClass} {t : Task} {s : ℝ}
    (h : Pathwise.{0} n D t s R q) : Pathwise.{u} n D t s R q := by
  obtain ⟨Ω,m,μ,p,ask,out,ready⟩ := h
  let := m
  let := p
  let e : Ω ≃ᵐ ULift.{u} Ω := MeasurableEquiv.ulift.symm
  let ask' (w : ULift.{u} Ω) := ask w.down
  let out' (w : ULift.{u} Ω) := out w.down
  refine ⟨ULift.{u} Ω, inferInstance, μ.map ULift.up, inferInstance, ask', out', ?_⟩
  intro A hA
  obtain ⟨paid,ok⟩ := ready A hA
  refine ⟨fun w => paid w.down, ?_⟩
  let cost (w : ULift.{u} Ω) : ℝ := queryCount (observe ask' R A w)
  refine ⟨ok.mcost.comp measurable_down, (integrable_map_equiv e cost).2 ok.icost,
    (integral_map_equiv e cost).le.trans ok.cost, ok.mwin.preimage measurable_down, ?_⟩
  let wins := {w | Good A s t (out w (observe ask R A w))}
  change (2/3 : ℝ) ≤ (μ.map (ULift.up : Ω → ULift.{u} Ω)).real (ULift.down ⁻¹' wins)
  calc
    (2/3 : ℝ) ≤ μ.real (ULift.up ⁻¹' (ULift.down ⁻¹' wins : Set (ULift.{u} Ω))) := ok.win
    _ = _ := (map_measureReal_apply measurable_up (ok.mwin.preimage measurable_down)).symm

#print axioms lift_pathwise
end
end Paper01.CurveBudgetOptimal
