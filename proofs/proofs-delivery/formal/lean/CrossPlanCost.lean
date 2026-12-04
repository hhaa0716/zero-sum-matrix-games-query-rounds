import CrossPlanBase
import CrossCells

/-! The final restricted game consumes one rectangle batch, without a scan of
the lines supporting its strategies. Charge the actual alternating schedule
by the union of the phase rectangles and support lines. -/

namespace BinaryReduction.CrossPlan

open Finset CrossCompress CrossHistory CrossRun
noncomputable section

variable {n m : ℕ} [NeZero n] {δ : ℝ}

theorem footprint_le (hδ : 0 < δ) (r c : Fin m → Fin n)
    (A : (Fin n × Fin n) → ℚ) (N b : ℕ)
    (preterminal : ∀ t < N, withinCap (pay A) δ b
      (phaseAt (pay A) δ (seed r c) (select (pay A) (pay_range A) hδ) t)) :
    ((range (2*N+1)).biUnion (cells hδ r c A)).card ≤
      min (n^2) ((m+(N+1)*b)^2+2*n*(supportSize n δ)*(N+1)) := by
  let R := state hδ r c A
  let P := tupleAt hδ r c A
  let U := CrossCells.requested (fun t => (R t).rows) (fun t => (R t).cols)
    (fun t => univ.image (P t).a) (fun t => univ.image (P t).b) (N+1)
  have incl : (range (2*N+1)).biUnion (cells hδ r c A) ⊆ U := by
    intro ij hij
    obtain ⟨q,hq,hij⟩ := mem_biUnion.mp hij
    have hq' := mem_range.mp hq
    let t := q/2
    have ht : t ∈ range (N+1) := mem_range.mpr (by dsimp [t]; omega)
    by_cases even : q % 2 = 0
    · have parity : q = 2*t := by dsimp [t]; omega
      have here : ij ∈ (R t).rows ×ˢ (R t).cols := by
        simpa only [parity, cells_even] using hij
      exact mem_union_left _ <| mem_biUnion.mpr ⟨t, ht, here⟩
    · have parity : q = 2*t+1 := by dsimp [t]; omega
      have here : ij ∈ CrossCells.cross (univ.image (P t).a) (univ.image (P t).b) := by
        simpa only [parity, cells_odd] using hij
      exact mem_union_right _ <| mem_biUnion.mpr ⟨t, ht, here⟩
  have size (f : Fin m → Fin n) : (univ.image f).card ≤ m := by
    simpa using card_image_le (s := (univ : Finset (Fin m))) (f := f)
  apply (card_le_card incl).trans
  exact CrossCells.cross_prefix (pay A) δ (seed r c) (select (pay A) (pay_range A) hδ)
    m b (supportSize n δ) (N+1) (N+1) (le_refl _)
    (fun t => (P t).a) (fun t => (P t).b) ⟨size r, size c⟩
    (fun t ht => preterminal t (by omega))

#print axioms footprint_le
end
end BinaryReduction.CrossPlan
