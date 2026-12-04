import CachedCompiler
import RandomizedCompiler

/-! A single cached history-only algorithm for a whole private-tape
family. Every possible tape obeys both cost caps. -/
namespace Paper01.Upper.CachedRandomizedCompiler
open MeasureTheory Finset Paper01.Adaptive CausalCompiler
variable {Ω Cell Entry Result : Type} [Fintype Cell] [DecidableEq Cell]

theorem compile [MeasurableSpace Ω] (μ : Measure Ω) (ok : Board Cell Entry → Prop)
    (P : Ω → Board Cell Entry → ℕ → List Cell) (answer : Ω → Board Cell Entry → Result)
    (T : ℕ) (fallback : Result) (wins : Board Cell Entry → Result → Prop) (p : ℝ)
    (bound : ℕ) (causal : ∀ w, Causal ok (P w) (answer w) T)
    (cost : ∀ A, ok A → ∀ w, (∑ j ∈ range T, (P w A j).length) ≤ bound)
    (success : ∀ A, ok A → MeasurableSet {w | wins A (answer w A)} ∧
        p ≤ μ.real {w | wins A (answer w A)}) :
    ∃ (ask : Ω → Rule Cell Entry) (out : Ω → Transcript Cell Entry → Result),
      ∀ A, ok A →
        let tr := fun w => run (ask w) (fun _ => A) T
        (∀ w, out w (tr w) = answer w A) ∧
        (∀ w, queryCount (tr w) ≤ min (Fintype.card Cell) bound) ∧
        MeasurableSet {w | wins A (out w (tr w))} ∧ p ≤ μ.real {w | wins A (out w (tr w))} := by
  classical
  choose ask out valid using fun w => CachedCompiler.compile (causal w) fallback
  refine ⟨ask,out,?_⟩
  intro A hA tr
  have eq (w : Ω) : out w (tr w) = answer w A := (valid w A hA).1
  have limit (w : Ω) : queryCount (tr w) ≤ min (Fintype.card Cell) bound :=
    (valid w A hA).2.trans (min_le_min_left _ (cost A hA w))
  exact ⟨eq,limit,by simpa only [eq] using (success A hA).1,
    by simpa only [eq] using (success A hA).2⟩

#print axioms compile
end Paper01.Upper.CachedRandomizedCompiler
