import RealPromise
import ValueQueryModel

/-! The degree-two hard class of the lower bound is contained in the
original sparse promise at every fixed degree at least two. This checks
the input-model comparison in addition to OutputMatch's output comparison. -/
namespace Paper01.Upper.HardClass
open Finset Paper01.ValueQueryModel
variable {n d : ℕ}

theorem legal_is_sparse {A : MatrixInput n} (h : legal A) (hd : 2 ≤ d) :
    Nonempty (Baseline.RealSparse A d) := by
  classical
  obtain ⟨unit, base, rows, cols⟩ := h
  let E (i j : Fin n) : ℝ := (A i j : ℝ) - (base i : ℝ)
  refine ⟨⟨fun i => (base i : ℝ), fun _ => 0, E, ?_, unit, ?_, ?_⟩⟩
  · intro i j; dsimp [E]; ring
  · intro i
    obtain ⟨S, card, off⟩ := rows i
    refine (card_le_card (t := S) ?_).trans (card.trans hd)
    intro j hj
    by_contra hnot
    apply (mem_filter.mp hj).2
    simp [E, off j hnot]
  · intro j
    obtain ⟨S, card, off⟩ := cols j
    refine (card_le_card (t := S) ?_).trans (card.trans hd)
    intro i hi
    by_contra hnot
    apply (mem_filter.mp hi).2
    simp [E, off i hnot]

#print axioms legal_is_sparse
end Paper01.Upper.HardClass
