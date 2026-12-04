import CausalCompiler
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Real

/-! Private-tape upper-bound adapter. On a fixed input the true success
event agrees pointwise with that of the transcript-only algorithm, even
though code branches and the queries vary with the private tape. -/
namespace Paper01.Upper.RandomizedCompiler
open MeasureTheory Paper01.Adaptive CausalCompiler
variable {Ω Cell Entry Result : Type}

theorem compile [MeasurableSpace Ω] (μ : Measure Ω) (ok : Board Cell Entry → Prop)
    (P : Ω → Board Cell Entry → ℕ → List Cell) (answer : Ω → Board Cell Entry → Result)
    (T : ℕ) (fallback : Result) (wins : Board Cell Entry → Result → Prop) (p : ℝ)
    (bound : ℕ) (causal : ∀ w, Causal ok (P w) (answer w) T)
    (cost : ∀ A, ok A → ∀ w, (∑ j ∈ Finset.range T, (P w A j).length) ≤ bound)
    (success : ∀ A, ok A → MeasurableSet {w | wins A (answer w A)} ∧
        p ≤ μ.real {w | wins A (answer w A)}) :
    ∃ (ask : Ω → Rule Cell Entry) (out : Ω → Transcript Cell Entry → Result),
      ∀ A, ok A →
        let tr := fun w => run (ask w) (fun _ => A) T
        (∀ w, out w (tr w) = answer w A) ∧ (∀ w, queryCount (tr w) ≤ bound) ∧
        MeasurableSet {w | wins A (out w (tr w))} ∧ p ≤ μ.real {w | wins A (out w (tr w))} := by
  let ask := fun w => queryRule ok (P w)
  let out := fun w => readOutput fallback ok (P w) (answer w) T
  refine ⟨ask, out, ?_⟩
  intro A hA tr
  have eq (w : Ω) : out w (tr w) = answer w A := compiled_output (causal w) A hA fallback
  have limit (w : Ω) : queryCount (tr w) ≤ bound :=
    (compiled_cost (causal w) A hA).trans_le (cost A hA w)
  exact ⟨eq, limit, by simpa only [eq] using (success A hA).1,
    by simpa only [eq] using (success A hA).2⟩

#print axioms compile
end Paper01.Upper.RandomizedCompiler
