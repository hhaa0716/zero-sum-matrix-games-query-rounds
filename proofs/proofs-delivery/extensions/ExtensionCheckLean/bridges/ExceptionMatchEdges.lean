import ExceptionOriginal
import ExceptionScanOriginal

/-! Relation between a labelled witness returned by the stopped scan and the
finite edge set expected by an arbitrary private-tape algorithm. -/
namespace Paper01.Graph.ExceptionMatchEdges

open Finset DegreeException ObservedMatching HiddenSearch.ExceptionGraph
open HiddenSearch.ExceptionGraph.Original

/-- Discard the labels of the decoded matched edges. A missing result returns
the empty edge set. Row is the first coordinate of an address. -/
def edgeOutput {n k : ℕ} (o : Option (Witness (Fin n) (Fin n) k)) : Finset (Fin n × Fin n) :=
  match o with
  | none => ∅
  | some w => univ.image fun i => (w.row i, w.col i)

/-- Every legal original edge set appears in the neighbour-list definition
with exactly the same size, including the empty matching. -/
theorem matching_size {n : ℕ} {G : Fin n → Fin n → Bool}
    {E : Finset (Fin n × Fin n)} (hm : IsMatching (fun e => G e.1 e.2) E) :
    HasMatching (columnNeighbors G) E.card := by
  let C := E.image Prod.snd
  have pick (c : ↥C) : ∃ e ∈ E, e.2 = c.1 := mem_image.mp c.2
  let e (c : ↥C) := (pick c).choose
  have hem (c : ↥C) : e c ∈ E := (pick c).choose_spec.1
  have hec (c : ↥C) : (e c).2 = c.1 := (pick c).choose_spec.2
  refine ⟨C, card_image_of_injOn hm.2.2, fun c => (e c).1, ?_, ?_⟩
  · intro i j h
    apply Subtype.ext
    exact (hec i).symm.trans ((congrArg Prod.snd (hm.2.1 (hem i) (hem j) h)).trans (hec j))
  · intro c
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    rw [← hec c]
    exact hm.1 _ (hem c)

theorem succeeds_maximum {n d : ℕ} {G : Fin n → Fin n → Bool}
    {o : Option (Witness (Fin n) (Fin n) (d+1))} (h : ExceptionScanOriginal.Succeeds G o) :
    Maximum (fun e => G e.1 e.2) (edgeOutput o) := by
  obtain ⟨w, rfl, hw, hmax⟩ := h
  let pair (i : Fin (d+1)) := (w.row i, w.col i)
  change IsMatching _ (univ.image pair) ∧ ∀ E, IsMatching _ E → E.card ≤ (univ.image pair).card
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · intro e he
      obtain ⟨i, _, rfl⟩ := mem_image.mp he
      exact (mem_filter.mp (hw.2.2 i)).2
    · intro e he e' he' hrow
      obtain ⟨i, _, rfl⟩ := mem_image.mp he
      obtain ⟨j, _, rfl⟩ := mem_image.mp he'
      exact congrArg pair (hw.2.1 hrow)
    · intro e he e' he' hcol
      obtain ⟨i, _, rfl⟩ := mem_image.mp he
      obtain ⟨j, _, rfl⟩ := mem_image.mp he'
      exact congrArg pair (hw.1 hcol)
  · have hi : Function.Injective pair := fun i j h => hw.1 (congrArg Prod.snd h)
    rw [card_image_of_injective _ hi, card_univ, Fintype.card_fin]
    exact fun E hE => hmax E.card (matching_size hE)

/-- The common public promise supplies all the assumptions needed by the
physical adjacency scan, without any access to the hidden matrix in setup. -/
theorem public_promises {n d : ℕ} {H : Finset (Fin n)} {G : Fin n × Fin n → Bool}
    (hg : Admissible d H G) :
    let A := fun i j => G (i,j)
    (∀ c, d ≤ (columnNeighbors A c).card) ∧
    (∃ c ∈ H, d+1 ≤ (columnNeighbors A c).card) ∧
    (univ.biUnion (columnNeighbors A)).card ≤ d+1 := by
  obtain ⟨hdeg, ⟨c, hc, hfull⟩, T, ht, hactive⟩ := hg
  refine ⟨?_, ⟨c, hc, hfull.ge⟩, ?_⟩
  · intro j
    rcases hdeg j with h | h
    · exact h.ge
    · exact (Nat.le_succ d).trans h.ge
  · apply (card_le_card (t := T) ?_).trans ht
    intro r hr
    obtain ⟨j, _, he⟩ := mem_biUnion.mp hr
    exact hactive r j (mem_filter.mp he).2

#print axioms succeeds_maximum
#print axioms public_promises
end Paper01.Graph.ExceptionMatchEdges
