import Endpoint14.SquareLayout
import Endpoint14.TreeSparsity

/-! Counts on the actual public logical layout prior to phase doubling.
The padded rows all select the prescribed background row. Every core
column has a single copy; the remaining columns are balanced across units. -/
namespace Endpoint14.LogicalSupport

open SquareLayout PhysicalTree PrefixCount Phase Calibration
open scoped Classical

noncomputable section

variable {a k R m g N : ℕ}

def board (w : World a k R m) (b : Bool) (hg : 0 < g)
    (rf : Fintype.card (RowBase a k R g) ≤ N) (cf : Fintype.card (CoreCol a k m)+g ≤ N)
    (i j : Fin N) : Entry :=
  withUnits (coreEntry w b) g (logicalRow (.inl none) rf i) (logicalCol hg cf j)

theorem column_support (w : World a k R m) (b : Bool) (hg : 0 < g)
    (rf : Fintype.card (RowBase a k R g) ≤ N) (cf : Fintype.card (CoreCol a k m)+g ≤ N)
    (j : Fin N) : (Finset.univ.filter fun i => board w b hg rf cf i j ≠ .zero).card ≤ 3 := by
  classical
  let rr := logicalRow (.inl none) rf
  let c := logicalCol hg cf j
  let pred (r : RowBase a k R g) := withUnits (coreEntry w b) g r c ≠ .zero
  have h0 : withUnits (coreEntry w b) g (.inl none) c = .zero := by cases c <;> rfl
  have map_count : (Finset.univ.filter fun i => pred (rr i)).card ≤
      (Finset.univ.filter pred).card := by
    apply Finset.card_le_card_of_injOn rr
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
    · intro i hi i' _ he
      have nz := (Finset.mem_filter.mp hi).2
      have ne : (.inl none : RowBase a k R g) ≠ rr i := by
        intro e
        apply nz
        rw [← e]
        exact h0
      exact (nonpad_row_unique (.inl none) rf (rr i) ne).unique rfl he.symm
  have bound := TreeSparsity.logical_sparsity w b g c
  rw [Finset.sum_boole] at bound
  exact map_count.trans bound

theorem core_row_support (w : World a k R m) (b : Bool) (hg : 0 < g)
    (rf : Fintype.card (RowBase a k R g) ≤ N) (cf : Fintype.card (CoreCol a k m)+g ≤ N)
    (i : Fin N) (r : Option (CoreRow a k R))
    (row : logicalRow (.inl none) rf i = .inl r) :
    (Finset.univ.filter fun j => board w b hg rf cf i j ≠ .zero).card ≤
      Fintype.card (CoreCol a k m) := by
  classical
  let index (c : CoreCol a k m) := (cols hg cf).symm (.inl c)
  have right (c : CoreCol a k m) : logicalCol hg cf (index c) = .inl c := by
    simp [logicalCol,index,forgetCopies]
  have cover : Finset.univ.filter (fun j => board w b hg rf cf i j ≠ .zero) ⊆
      Finset.univ.image index := by
    intro j hj
    have nz := (Finset.mem_filter.mp hj).2
    cases he : logicalCol hg cf j with
    | inl c =>
      exact Finset.mem_image.mpr ⟨c,Finset.mem_univ _,
        (core_fiber_unique hg cf c).unique (right c) he⟩
    | inr u =>
      apply False.elim
      exact nz (by simp [board,row,he,withUnits])
  exact (Finset.card_le_card cover).trans (Finset.card_image_le.trans (Finset.card_univ.le))

private theorem unit_entry (w : World a k R m) (b : Bool) (hg : 0 < g)
    (rf : Fintype.card (RowBase a k R g) ≤ N) (cf : Fintype.card (CoreCol a k m)+g ≤ N)
    (i : Fin N) (u : Fin g) (row : logicalRow (.inl none) rf i = .inr u) (j : Fin N) :
    board w b hg rf cf i j = if logicalCol hg cf j = .inr u then .pos else .zero := by
  cases e : logicalCol hg cf j with
  | inl c => simp [board,row,e,withUnits]
  | inr v =>
    by_cases h : u = v
    · subst v
      simp [board,row,e,withUnits]
    · simp [board,row,e,withUnits,h,Ne.symm h]

theorem unit_row_nonneg (w : World a k R m) (b : Bool) (hg : 0 < g)
    (rf : Fintype.card (RowBase a k R g) ≤ N) (cf : Fintype.card (CoreCol a k m)+g ≤ N)
    (i : Fin N) (u : Fin g) (row : logicalRow (.inl none) rf i = .inr u) (j : Fin N) :
    0 ≤ (board w b hg rf cf i j).pay := by
  rw [unit_entry w b hg rf cf i u row j]
  split <;> norm_num [Entry.pay]

theorem unit_row_support (w : World a k R m) (b : Bool) (hg : 0 < g)
    (rf : Fintype.card (RowBase a k R g) ≤ N) (cf : Fintype.card (CoreCol a k m)+g ≤ N)
    (i : Fin N) (u : Fin g) (row : logicalRow (.inl none) rf i = .inr u) :
    (Finset.univ.filter fun j => board w b hg rf cf i j ≠ .zero).card =
      balance (N-Fintype.card (CoreCol a k m)) g u := by
  classical
  have sets : Finset.univ.filter (fun j => board w b hg rf cf i j ≠ .zero) =
      Finset.univ.filter (fun j => logicalCol hg cf j = .inr u) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    rw [unit_entry w b hg rf cf i u row j]
    by_cases h : logicalCol hg cf j = .inr u <;> simp [h]
  rw [sets]
  have card := unit_fiber_card hg cf u
  rw [Fintype.card_subtype] at card
  exact card

theorem balance_le_div_add_one (N K g : ℕ) (u : Fin g) :
    balance (N-K) g u ≤ N/g+1 := by
  have h : (N-K)/g ≤ N/g := Nat.div_le_div_right (Nat.sub_le N K)
  unfold balance
  split <;> omega

end
end Endpoint14.LogicalSupport
