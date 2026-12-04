import SparseProtocol
import SparseInput
import CausalComposition

/-! The public input to a sparse threshold stage consists only of a
rational entry oracle, the degree, the threshold and the tolerance. This
stage first obtains the unknown baselines from an actual entry batch. -/

namespace Paper01.Upper.OriginalStageProtocol
open Finset
open scoped Classical
variable {n : ℕ}

noncomputable def initialCells (n d : ℕ) : List (Fin n × Fin n) :=
  if 4*d+1 ≤ n then
    ((univ ×ˢ SparseInput.cols n d) ∪ (SparseInput.rows n d ×ˢ univ)).toList
  else (univ : Finset (Fin n × Fin n)).toList

noncomputable def initialPlan (d : ℕ) : CausalCompiler.Plans (Fin n × Fin n) ℚ :=
  fun _ t => if t = 0 then initialCells n d else []

noncomputable def decode [Nonempty (Fin n)] (d : ℕ) (A : SparseProtocol.Board n) :
    (Fin n → ℝ) × (Fin n → ℝ) :=
  (SparseInput.b (fun i j => A (i,j)) d, SparseInput.c (fun i j => A (i,j)) d)

theorem initial_causal [Nonempty (Fin n)] (d : ℕ) :
    CausalCompiler.Causal (fun _ => True) (initialPlan (n := n) d) (decode d) 1 := by
  constructor
  · intro A B _ _ t _ _; rfl
  · intro A B _ _ h
    have same : ∀ i j, i ∈ SparseInput.rows n d ∨ j ∈ SparseInput.cols n d → A (i,j) = B (i,j) := by
      intro i j hij
      apply h 0 (by omega)
      simp only [initialPlan, if_true]
      by_cases hf : 4*d+1 ≤ n
      · simpa [initialCells, hf, or_comm] using hij
      · simp [initialCells, hf]
    obtain ⟨hb, hc⟩ := SparseInput.decoded_local (A := fun i j => A (i,j))
      (A' := fun i j => B (i,j)) d same
    exact Prod.ext hb hc

noncomputable def length (ε : ℝ) := 1 + SparseProtocol.stageLength ε

noncomputable def plan [Nonempty (Fin n)] (d : ℕ) (v ε : ℝ) :
    CausalCompiler.Plans (Fin n × Fin n) ℚ :=
  CausalCompiler.appendPlan (initialPlan d) 1 (decode d)
    (fun k => SparseProtocol.plan k.1 k.2 v ε d)

noncomputable def answer [Nonempty (Fin n)] (d : ℕ) (v ε : ℝ) (A : SparseProtocol.Board n) :=
  SparseInput.stage (fun i j => A (i,j)) d v ε

theorem decoded_answer [Nonempty (Fin n)] (d : ℕ) (v ε : ℝ) (A : SparseProtocol.Board n) :
    SparseProtocol.answer (decode d A).1 (decode d A).2 v ε d A = answer d v ε A := by
  rw [answer, SparseInput.stage_eq]
  rfl

/-- The actual threshold output, including the small-board fallback and the
trial that first becomes infeasible, comes from one history-only schedule. -/
theorem causal [Nonempty (Fin n)] (d : ℕ) (v ε : ℝ) :
    CausalCompiler.Causal (fun _ => True) (plan (n := n) d v ε)
      (answer d v ε) (length ε) := by
  have h := CausalCompiler.append_causal (initial_causal (n := n) d)
    (fun k => SparseProtocol.stageCausal k.1 k.2 v ε d)
  simpa only [plan, length, decoded_answer] using h

#print axioms causal
end Paper01.Upper.OriginalStageProtocol
