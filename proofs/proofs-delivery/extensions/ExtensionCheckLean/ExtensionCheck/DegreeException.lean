import Mathlib.Combinatorics.Hall.Finite

/-! The full-degree-column exception in Appendix L, in the finite adjacency model. -/

namespace Paper01.Graph.DegreeException

variable {Column Row : Type*} [Fintype Column] [DecidableEq Row]

/-- A matching of size `k` consists of `k` columns and distinct adjacent rows. -/
def HasMatching (neighbors : Column → Finset Row) (k : ℕ) : Prop :=
  ∃ columns : Finset Column, columns.card = k ∧
    ∃ f : ↥columns → Row, Function.Injective f ∧ ∀ j : ↥columns, f j ∈ neighbors j.1

/-- If all columns have degree at least `d`, a column has degree `d+1`,
and at most `d+1` rows occur, the maximum matching size is exactly `d+1`.
The number of columns may be any value at least `d+1`. -/
theorem maximum_matching_of_full_column (neighbors : Column → Finset Row) (d : ℕ)
    (hcolumns : d + 1 ≤ Fintype.card Column)
    (hdegree : ∀ j, d ≤ (neighbors j).card)
    (hfull : ∃ j, d + 1 ≤ (neighbors j).card)
    (hactive : (Finset.univ.biUnion neighbors).card ≤ d + 1) :
    HasMatching neighbors (d + 1) ∧ ∀ k, HasMatching neighbors k → k ≤ d + 1 := by
  classical
  obtain ⟨full, hfull⟩ := hfull
  have hsingleton : ({full} : Finset Column).card ≤ d + 1 := by simp
  obtain ⟨columns, hmem, _, hcard⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ ({full} : Finset Column)) hsingleton (by simpa using hcolumns)
  have hfullmem : full ∈ columns := hmem (by simp)
  let family : ↥columns → Finset Row := fun j => neighbors j
  constructor
  · refine ⟨columns, hcard,
      (Finset.all_card_le_biUnion_card_iff_existsInjective' family).mp ?_⟩
    intro s
    by_cases hs : s.Nonempty
    · by_cases hsmall : s.card ≤ d
      · obtain ⟨j, hj⟩ := hs
        exact hsmall.trans ((hdegree j).trans
          (Finset.card_le_card (Finset.subset_biUnion_of_mem family hj)))
      · have htotal : (Finset.univ : Finset ↥columns).card = d + 1 := by simpa using hcard
        have hsall : s = Finset.univ := Finset.eq_of_subset_of_card_le
          (Finset.subset_univ s) (by omega)
        subst s
        rw [htotal]
        exact hfull.trans (Finset.card_le_card
          (Finset.subset_biUnion_of_mem family (Finset.mem_univ (⟨full, hfullmem⟩ : ↥columns))))
    · simp [Finset.not_nonempty_iff_eq_empty.mp hs]
  · rintro k ⟨selected, hsize, f, hinj, hadj⟩
    let active := Finset.univ.biUnion neighbors
    let intoActive (j : ↥selected) : ↥active :=
      ⟨f j, Finset.mem_biUnion.mpr ⟨j.1, Finset.mem_univ _, hadj j⟩⟩
    have hinjActive : Function.Injective intoActive :=
      fun _ _ heq => hinj (congrArg Subtype.val heq)
    have hbound := Fintype.card_le_of_injective intoActive hinjActive
    simp only [Fintype.card_coe] at hbound
    exact hsize ▸ hbound.trans hactive

#print axioms maximum_matching_of_full_column

/-- Decode a column of the original square Boolean adjacency table. -/
def columnNeighbors {n : ℕ} (board : Fin n → Fin n → Bool) (j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun i => board i j = true

/-- An input-independent answer for a zero-batch rule on Appendix L's promise.
The public candidate set contains a full column. The unknown active rows need
only be contained in a set of size at most `d+1`. -/
theorem zero_query_size {n d : ℕ} (hn : d + 1 ≤ n) (candidates : Finset (Fin n)) :
    ∃ answer : ℕ, ∀ board : Fin n → Fin n → Bool,
      (∀ j, ((columnNeighbors board j).card = d ∨ (columnNeighbors board j).card = d + 1)) →
      (∃ j ∈ candidates, (columnNeighbors board j).card = d + 1) →
      (∃ active : Finset (Fin n), active.card ≤ d + 1 ∧
        ∀ i j, board i j = true → i ∈ active) →
      HasMatching (columnNeighbors board) answer ∧
        ∀ k, HasMatching (columnNeighbors board) k → k ≤ answer := by
  refine ⟨d + 1, ?_⟩
  intro board hdegree hfull hrows
  obtain ⟨j, _, hj⟩ := hfull
  obtain ⟨active, hcard, hrow⟩ := hrows
  refine maximum_matching_of_full_column _ d (by simpa using hn) ?_ ⟨j, hj.ge⟩ ?_
  · intro c
    rcases hdegree c with h | h <;> omega
  · apply le_trans (Finset.card_le_card ?_) hcard
    apply Finset.biUnion_subset.mpr
    intro c _ i hi
    exact hrow i c (Finset.mem_filter.mp hi).2

#print axioms zero_query_size

end Paper01.Graph.DegreeException
