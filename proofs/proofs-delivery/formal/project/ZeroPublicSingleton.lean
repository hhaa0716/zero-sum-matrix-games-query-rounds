import GroupedQueryUpper
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! One batch reads the sole rational entry. The decoder returns a bracket
with both endpoints equal to the observed payoff. The measurable running
cost and both accuracy claims concern that same transcript, for any private
seed space. -/
namespace Paper01.Upper.ZeroPublicSingleton

open MeasureTheory Paper01.Adaptive GroupedQueryUpper IntervalSolver
noncomputable section

variable {Ω : Type*}

def ask (_ : Ω) : Rule (Fin 1 × Fin 1) ℚ := fun t _ =>
  if t = 0 then [(0, 0)] else []

def decode (_ : Ω) (h : Transcript (Fin 1 × Fin 1) ℚ) : State (Fin 1) (Fin 1) :=
  let v : ℝ := match h with
    | [[(_, u)]] => (u : ℝ)
    | _ => 0
  ⟨v, v, GroupedSingleton.strategy, GroupedSingleton.strategy⟩

theorem read_exact (w : Ω) (A : MatrixBoard 1) :
    let h := run (ask w) (fun _ => A) 1
    let b := decode w h
    queryCount h = 1 ∧ fullGap (realBoard A) b.row b.col = 0 ∧
      midpoint b = gameValue (realBoard A) := by
  obtain ⟨gap, value⟩ := GroupedSingleton.exact_output (realBoard A)
  refine ⟨rfl, gap, ?_⟩
  change ((A (0, 0) : ℝ) + A (0, 0)) / 2 = gameValue (realBoard A)
  rw [← value]
  change ((A (0, 0) : ℝ) + A (0, 0)) / 2 = A (0, 0)
  ring

/-- The exact public guarantee includes every seed and every rational
one-cell board. It uses one fixed batch regardless of its value. -/
theorem protocol [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : MatrixBoard 1) (s : ℝ) (hs : 0 ≤ s) :
    let tr := fun w : Ω => run (ask w) (fun _ => A) 1
    (∀ w, let b := decode w (tr w)
      fullGap (realBoard A) b.row b.col ≤ s ∧ |midpoint b - gameValue (realBoard A)| ≤ s/2) ∧
    (∀ w, queryCount (tr w) = 1) ∧
    Measurable (fun w => queryCount (tr w)) ∧
    Integrable (fun w => (queryCount (tr w) : ℝ)) μ ∧
    (∫ w, (queryCount (tr w) : ℝ) ∂μ) = 1 := by
  dsimp only
  have cost : (fun w : Ω => (queryCount (run (ask w) (fun _ => A) 1) : ℝ)) =
      fun _ => 1 := by
    funext w
    rw [(read_exact w A).1, Nat.cast_one]
  refine ⟨?_, fun w => (read_exact w A).1, ?_, ?_, ?_⟩
  · intro w
    obtain ⟨_, g, v⟩ := read_exact w A
    rw [g, v, sub_self, abs_zero]
    exact ⟨hs, by positivity⟩
  · exact (measurable_const : Measurable (fun _ : Ω => (1 : ℕ)))
  · rw [cost]
    exact integrable_const _
  · rw [cost]
    simp

#print axioms read_exact
#print axioms protocol
end
end Paper01.Upper.ZeroPublicSingleton
