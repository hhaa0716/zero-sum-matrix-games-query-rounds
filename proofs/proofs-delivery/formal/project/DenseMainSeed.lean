import DenseMain
import VaryingSeed
import DenseUniformPath

/-! Source-level dense algorithm realized on the same product of uniform
private random variables for all input matrices at fixed precision. -/
namespace Paper01.Upper.DenseMainSeed

open MeasureTheory DenseStage StageBudget DenseExplicit
open scoped Classical
noncomputable section

variable {n : ℕ} [NeZero n]

abbrev Seeds (s : ℝ) (hs : 0 < s) := Fin (stages s hs) → unitInterval
def law (s : ℝ) (hs : 0 < s) : Measure (Seeds s hs) :=
  Measure.pi (fun _ : Fin (stages s hs) => (volume : Measure unitInterval))
instance (s : ℝ) (hs : 0 < s) : IsProbabilityMeasure (law s hs) := by
  unfold law
  infer_instance

def sample (A : Matrix n) (ξ : ℝ) (j : ℕ) (state : DenseOuter.State n) (u : unitInterval) :
    DenseOuter.Choices n (1/4) (rows n ξ) (columns n ξ) (empirical n ξ) j :=
  DenseUniformPath.stage A (DenseOuter.mid state) (tolerance j) (1/4) u

def outcome (A : Matrix n) (s : ℝ) (hs : 0 < s) (u : Seeds s hs) : DenseOuter.State n :=
  let ξ := allowance s hs
  VaryingSeed.run (sample A ξ)
    (DenseOuter.advance A (1/4) (rows n ξ) (columns n ξ) (empirical n ξ))
    (stages s hs) 0 (some (IntervalSolver.initial (DenseMain.initial n) (DenseMain.initial n))) u

/-- This succeeds only when the algorithm actually returned a bracket
whose saved strategies and midpoint satisfy both conclusions. -/
def success (A : Matrix n) (s : ℝ) (hs : 0 < s) : Set (Seeds s hs) :=
  {u | ¬ DenseOuter.unsuccessful A s (outcome A s hs u)}

theorem success_probability (A : Matrix n) (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (s : ℝ) (hs : 0 < s) :
    MeasurableSet (success A s hs) ∧ 5/6 ≤ (law s hs).real (success A s hs) := by
  let ξ := allowance s hs
  let bad := {u : Seeds s hs | DenseOuter.unsuccessful A s (outcome A s hs u)}
  have hlaw := VaryingSeed.event_law (volume : Measure unitInterval)
    (DenseOuter.weight A (1/4) (rows n ξ) (columns n ξ) (empirical n ξ)) (sample A ξ)
    (DenseOuter.advance A (1/4) (rows n ξ) (columns n ξ) (empirical n ξ))
    (DenseOuter.unsuccessful A s)
    (fun j x z => (DenseUniformPath.stage_atom A (DenseOuter.mid x) (tolerance j) (1/4) z).1)
    (fun j x z => (DenseUniformPath.stage_atom A (DenseOuter.mid x) (tolerance j) (1/4) z).2)
    (stages s hs) 0 (some (IntervalSolver.initial (DenseMain.initial n) (DenseMain.initial n)))
  change MeasurableSet bad ∧ (law s hs).real bad = DenseMain.risk A s hs at hlaw
  change MeasurableSet badᶜ ∧ 5/6 ≤ (law s hs).real badᶜ
  refine ⟨hlaw.1.compl, ?_⟩
  rw [probReal_compl_eq_one_sub hlaw.1, hlaw.2]
  linarith [DenseMain.failure_le A hA s hs]

#print axioms success_probability
end
end Paper01.Upper.DenseMainSeed
