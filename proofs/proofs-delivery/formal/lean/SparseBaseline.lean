import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The one-batch decoder for the unknown additive baselines in §6.
The decoder only evaluates entries in the chosen full rows and columns. -/

namespace Paper01.Upper.Baseline
open Finset

variable {n d : ℕ}
abbrev Matrix (n : ℕ) := Fin n → Fin n → ℚ

/-- Witness for the sparse promise. Its fields are used in the proof and are
not inputs to the baseline decoder. -/
structure Sparse (A : Matrix n) (d : ℕ) where
  b : Fin n → ℚ
  c : Fin n → ℚ
  E : Matrix n
  entry : ∀ i j, A i j = b i + c j + E i j
  in_unit : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1
  row_degree : ∀ i, (univ.filter fun j => E i j ≠ 0).card ≤ d
  col_degree : ∀ j, (univ.filter fun i => E i j ≠ 0).card ≤ d

/-- Returns the unique strict majority, and zero if there is none. -/
def majority {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℚ) : ℚ :=
  ∑ a ∈ (S.image f).filter (fun x => S.card < 2 * (S.filter (fun i => f i = x)).card), a

theorem majority_eq {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℚ)
    (a : ℚ) (h : S.card < 2 * (S.filter (fun i => f i = a)).card) :
    majority S f = a := by
  have hf : 0 < (S.filter fun i => f i = a).card := by omega
  obtain ⟨i, hi⟩ := card_pos.mp hf
  obtain ⟨hiS, hiEq⟩ := mem_filter.mp hi
  have hm : a ∈ S.image f := mem_image.mpr ⟨i, hiS, hiEq⟩
  have only : (S.image f).filter
      (fun x => S.card < 2 * (S.filter (fun j => f j = x)).card) = {a} := by
    ext x
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨_, hx⟩
      by_contra hne
      let X := S.filter fun j => f j = x
      let Y := S.filter fun j => f j = a
      have hd : Disjoint X Y := by
        refine disjoint_left.mpr ?_
        intro j hj hj'
        exact hne ((mem_filter.mp hj).2.symm.trans (mem_filter.mp hj').2)
      have hs : X ∪ Y ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
      have hu := card_le_card hs
      rw [card_union_of_disjoint hd] at hu
      dsimp [X, Y] at hu
      omega
    · rintro rfl
      exact ⟨hm, h⟩
  simp [majority, only]

/-- At most m bad observations leave a unique majority whenever 2m < |S|. -/
theorem majority_of_bad {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℚ)
    (a : ℚ) (m : ℕ) (hbad : (S.filter (fun i => f i ≠ a)).card ≤ m)
    (hl : 2*m < S.card) : majority S f = a := by
  apply majority_eq
  have hp := card_filter_add_card_filter_not (s := S) (fun i => f i = a)
  change (S.filter (fun i => f i = a)).card + (S.filter (fun i => f i ≠ a)).card = S.card at hp
  omega

def rowBase (A : Matrix n) (cols : Finset (Fin n)) (ref i : Fin n) : ℚ :=
  majority cols fun j => A i j - A ref j

def colBase (A : Matrix n) (rows cols : Finset (Fin n)) (ref j : Fin n) : ℚ :=
  majority rows fun i => A i j - rowBase A cols ref i

theorem rowBase_eq {A : Matrix n} (s : Sparse A d) (cols : Finset (Fin n))
    (hsize : 4*d < cols.card) (ref i : Fin n) :
    rowBase A cols ref i = s.b i - s.b ref := by
  apply majority_of_bad _ _ _ (2*d) _ (by omega)
  let B := univ.filter fun j => s.E i j ≠ 0
  let C := univ.filter fun j => s.E ref j ≠ 0
  have hsub : (cols.filter fun j => A i j - A ref j ≠ s.b i - s.b ref) ⊆ B ∪ C := by
    intro j hj
    by_contra hno
    have h₁ : s.E i j = 0 := by
      by_contra hn
      exact hno (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hn⟩))
    have h₂ : s.E ref j = 0 := by
      by_contra hn
      exact hno (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hn⟩))
    apply (mem_filter.mp hj).2
    rw [s.entry i j, s.entry ref j, h₁, h₂]
    ring
  have hb : B.card ≤ d := s.row_degree i
  have hc : C.card ≤ d := s.row_degree ref
  have hu := (card_le_card hsub).trans (card_union_le B C)
  omega

theorem colBase_eq {A : Matrix n} (s : Sparse A d) (rows cols : Finset (Fin n))
    (hr : 2*d < rows.card) (hc : 4*d < cols.card) (ref j : Fin n) :
    colBase A rows cols ref j = s.c j + s.b ref := by
  apply majority_of_bad _ _ _ d _ hr
  apply le_trans _ (s.col_degree j)
  apply card_le_card
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  intro he
  apply (mem_filter.mp hi).2
  rw [s.entry i j, rowBase_eq s cols hc ref i, he]
  ring

/-- Baseline recovery in one batch and exact deviations in the normalized gauge. -/
theorem recover {A : Matrix n} (s : Sparse A d) (rows cols : Finset (Fin n))
    (hr : 2*d < rows.card) (hc : 4*d < cols.card) (ref : Fin n) :
    rowBase A cols ref ref = 0 ∧ ∀ i j,
      A i j - (rowBase A cols ref i + colBase A rows cols ref j) = s.E i j := by
  refine ⟨by rw [rowBase_eq s cols hc]; ring, ?_⟩
  intro i j
  rw [s.entry, rowBase_eq s cols hc, colBase_eq s rows cols hr hc]
  ring

theorem majority_congr {ι : Type*} [DecidableEq ι] (S : Finset ι) (f g : ι → ℚ)
    (eq : ∀ i ∈ S, f i = g i) : majority S f = majority S g := by
  have hi : S.image f = S.image g := Finset.image_congr eq
  have hf (x : ℚ) : S.filter (fun i => f i = x) = S.filter (fun i => g i = x) :=
    filter_congr (fun i hi => by rw [eq i hi])
  simp only [majority, hi, hf]

/-- Independence from all entries outside the single query batch. -/
theorem local_reads {A A' : Matrix n} (rows cols : Finset (Fin n)) (ref : Fin n)
    (agree : ∀ i j, i ∈ rows ∨ j ∈ cols → A i j = A' i j) :
    (∀ i, rowBase A cols ref i = rowBase A' cols ref i) ∧
    (∀ j, colBase A rows cols ref j = colBase A' rows cols ref j) := by
  have hb (i : Fin n) : rowBase A cols ref i = rowBase A' cols ref i := by
    unfold rowBase
    apply majority_congr
    intro j hj
    rw [agree i j (Or.inr hj), agree ref j (Or.inr hj)]
  refine ⟨hb, ?_⟩
  intro j
  unfold colBase
  apply majority_congr
  intro i hi
  rw [agree i j (Or.inl hi), hb i]

theorem column_spread {A : Matrix n} (s : Sparse A d) (hn : 2*d < n) (j k : Fin n) :
    s.c j - s.c k ≤ 1 := by
  let B := univ.filter fun i => s.E i j ≠ 0
  let C := univ.filter fun i => s.E i k ≠ 0
  have h₁ : B.card ≤ d := s.col_degree j
  have h₂ : C.card ≤ d := s.col_degree k
  have hu := card_union_le B C
  have hlt : (B ∪ C).card < (univ : Finset (Fin n)).card := by
    simp only [card_univ, Fintype.card_fin]; omega
  obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hj : s.E i j = 0 := by
    by_contra h; exact hi (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩))
  have hk : s.E i k = 0 := by
    by_contra h; exact hi (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩))
  have ha := (s.in_unit i j).2
  have ha' := (s.in_unit i k).1
  rw [s.entry, hj] at ha
  rw [s.entry, hk] at ha'
  linarith

/-- With every entry in [0,1], the recovered background lies in [-1,2] and
all true deviations have absolute value at most two. -/
theorem amplitude {A : Matrix n} (s : Sparse A d) (hn : 2*d < n) (i j : Fin n) :
    -1 ≤ s.b i + s.c j ∧ s.b i + s.c j ≤ 2 ∧ |s.E i j| ≤ 2 := by
  let B := univ.filter fun k => s.E i k ≠ 0
  have hb : B.card ≤ d := s.row_degree i
  have hlt : B.card < (univ : Finset (Fin n)).card := by
    simp only [card_univ, Fintype.card_fin]; omega
  obtain ⟨k, _, hk⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hz : s.E i k = 0 := by
    by_contra h; exact hk (mem_filter.mpr ⟨mem_univ _, h⟩)
  obtain ⟨hl, hh⟩ := s.in_unit i k
  rw [s.entry, hz] at hl hh
  have h₁ := column_spread s hn j k
  have h₂ := column_spread s hn k j
  obtain ⟨hA, hA'⟩ := s.in_unit i j
  rw [s.entry] at hA hA'
  exact ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩

theorem query_batch_cost (rows cols : Finset (Fin n))
    (hr : rows.card = 2*d+1) (hc : cols.card = 4*d+1) :
    ((univ ×ˢ cols) ∪ (rows ×ˢ univ)).card ≤ n*(6*d+2) := by
  calc
    _ ≤ (univ ×ˢ cols).card + (rows ×ˢ univ).card := card_union_le _ _
    _ = n*(6*d+2) := by simp [hr, hc]; ring

/-- A single input-independent query batch has the advertised cardinality
bound and works simultaneously for every matrix with the degree promise. -/
theorem fixed_batch (hn : 4*d+1 ≤ n) :
    ∃ rows cols : Finset (Fin n), rows.card = 2*d+1 ∧ cols.card = 4*d+1 ∧
      ((univ ×ˢ cols) ∪ (rows ×ˢ univ)).card ≤ n*(6*d+2) ∧
      ∀ (A : Matrix n) (s : Sparse A d) (ref : Fin n),
        rowBase A cols ref ref = 0 ∧ ∀ i j,
          A i j - (rowBase A cols ref i + colBase A rows cols ref j) = s.E i j := by
  have hu : (univ : Finset (Fin n)).card = n := by simp
  obtain ⟨rows, _, hr⟩ := exists_subset_card_eq
    (s := (univ : Finset (Fin n))) (n := 2*d+1) (by omega)
  obtain ⟨cols, _, hc⟩ := exists_subset_card_eq
    (s := (univ : Finset (Fin n))) (n := 4*d+1) (by omega)
  exact ⟨rows, cols, hr, hc, query_batch_cost rows cols hr hc,
    fun _ s => recover s rows cols (by omega) (by omega)⟩

#print axioms recover
#print axioms local_reads
#print axioms amplitude
#print axioms query_batch_cost
#print axioms fixed_batch

end Paper01.Upper.Baseline
