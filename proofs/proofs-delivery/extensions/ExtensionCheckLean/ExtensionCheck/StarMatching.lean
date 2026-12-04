import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic

/-! Appendix L, fixed-degree-one case. A column's unique left endpoint
is used only to state the input promise and prove correctness. -/
namespace Paper01.StarForest

open Finset

set_option linter.unusedSectionVars false

variable {R C : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
variable [Inhabited R] [Inhabited C]

abbrev Board (R C : Type) := R → C → Bool

def Represents (G : Board R C) (owner : C → R) : Prop :=
  ∀ r c, G r c = true ↔ owner c = r

def active (owner : C → R) : Finset R := univ.image owner

/-- The row set and its assigned column define the edges of a matching. -/
def Legal (G : Board R C) (S : Finset R) (mate : R → C) : Prop :=
  (∀ r ∈ S, G r (mate r) = true) ∧ Set.InjOn mate (S : Set R)

def Maximum (G : Board R C) (S : Finset R) (mate : R → C) : Prop :=
  Legal G S mate ∧ ∀ (U : Finset R) (f : R → C), Legal G U f → U.card ≤ S.card

structure State (R C : Type) where
  found : Finset R
  mate : R → C
  remaining : Finset C

def emptyState : State R C := ⟨∅, fun _ => default, univ⟩

def Tracks (owner : C → R) (st : State R C) : Prop :=
  (∀ r ∈ st.found, owner (st.mate r) = r) ∧
  (∀ c, c ∈ st.remaining ↔ owner c ∉ st.found)

/-- This decoder sees only the Boolean answers to one submitted column. -/
noncomputable def decodeColumn (reply : R → Bool) : R :=
  if h : ∃ r, reply r = true then h.choose else default

theorem decodeColumn_correct {G : Board R C} {owner : C → R}
    (hG : Represents G owner) (c : C) :
    decodeColumn (fun r => G r c) = owner c := by
  have h : ∃ r, G r c = true := ⟨owner c, (hG _ _).2 rfl⟩
  simpa [decodeColumn, h] using ((hG h.choose c).1 h.choose_spec).symm

def remember (st : State R C) (r : R) (c : C) (row : C → Bool) : State R C :=
  ⟨insert r st.found, Function.update st.mate r c,
    st.remaining.filter fun j => row j = false⟩

theorem tracks_empty (owner : C → R) : Tracks owner emptyState := by
  simp [Tracks, emptyState]

theorem tracks_remember {G : Board R C} {owner : C → R}
    (hG : Represents G owner) {st : State R C} (hs : Tracks owner st) (c : C) :
    Tracks owner (remember st (owner c) c (G (owner c))) := by
  constructor
  · intro r hr
    rcases mem_insert.mp hr with he | hold
    · subst r; simp [remember]
    · by_cases he : r = owner c
      · subst r; simp [remember]
      · simpa [remember, Function.update_of_ne he] using hs.1 r hold
  · intro j
    have hb : G (owner c) j = false ↔ owner j ≠ owner c := by
      exact (Bool.eq_false_iff.trans (not_congr (hG (owner c) j)))
    simp only [remember, mem_filter, hs.2, hb, mem_insert, not_or]
    exact and_comm

theorem tracks_subset {owner : C → R} {st : State R C} (hs : Tracks owner st) :
    st.found ⊆ active owner := by
  intro r hr
  exact mem_image.mpr ⟨st.mate r, mem_univ _, hs.1 r hr⟩

theorem rows_legal {G : Board R C} {owner : C → R} (hG : Represents G owner)
    {S : Finset R} {mate : R → C} (h : ∀ r ∈ S, owner (mate r) = r) :
    Legal G S mate := by
  refine ⟨fun r hr => (hG r _).2 (h r hr), ?_⟩
  intro r hr r' hr' he
  exact (h r hr).symm.trans ((congrArg owner he).trans (h r' hr'))

theorem maximum_of_all {G : Board R C} {owner : C → R} (hG : Represents G owner)
    {S : Finset R} {mate : R → C} (h : ∀ r ∈ S, owner (mate r) = r)
    (hall : S = active owner) : Maximum G S mate := by
  refine ⟨rows_legal hG h, ?_⟩
  intro U f hU
  apply card_le_card
  intro r hr
  rw [hall]
  exact mem_image.mpr ⟨f r, mem_univ _, (hG r _).1 (hU.1 r hr)⟩

theorem complete_of_empty {owner : C → R} {st : State R C} (hs : Tracks owner st)
    (he : ¬st.remaining.Nonempty) : st.found = active owner := by
  apply Subset.antisymm (tracks_subset hs)
  intro r hr
  obtain ⟨c, _, rfl⟩ := mem_image.mp hr
  by_contra hn
  exact he ⟨c, (hs.2 c).2 hn⟩

/-- With at most one missing centre, the answer to one remaining column
identifies that centre, with no row batch. -/
theorem complete_of_one {owner : C → R} {st : State R C} (hs : Tracks owner st)
    {k : ℕ} (hk : (active owner).card ≤ k) (hcount : k ≤ st.found.card + 1)
    {c : C} (hc : c ∈ st.remaining) :
    insert (owner c) st.found = active owner := by
  have hn := (hs.2 c).1 hc
  apply eq_of_subset_of_card_le
  · exact insert_subset (mem_image.mpr ⟨c, mem_univ _, rfl⟩) (tracks_subset hs)
  · rw [card_insert_of_notMem hn]
    exact hk.trans hcount

end Paper01.StarForest

