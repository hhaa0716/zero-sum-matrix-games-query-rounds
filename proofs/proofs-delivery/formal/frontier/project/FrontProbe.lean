import CrossExplicitCompiler
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! Two-sided probe addresses and their cardinalities. Sampling with
replacement can repeat an action; a repeated address is paid at most once. -/
namespace BinaryReduction.FrontTwoBatch
open Finset

abbrev Cell (n : ℕ) := Fin n × Fin n

structure Probe (n d l : ℕ) where
  smallRows : Fin d → Fin n
  smallCols : Fin d → Fin n
  largeRows : Fin l → Fin n
  largeCols : Fin l → Fin n

structure Emp (n k : ℕ) where
  rows : Fin k → Fin n
  cols : Fin k → Fin n

def support {n k : ℕ} (a : Fin k → Fin n) : Finset (Fin n) := univ.image a

def lines {n k : ℕ} (r c : Fin k → Fin n) : Finset (Cell n) :=
  (support r ×ˢ univ) ∪ (univ ×ˢ support c)

def block {n d l : ℕ} (p : Probe n d l) : Finset (Cell n) :=
  lines p.smallRows p.smallCols ∪ (support p.largeRows ×ˢ support p.largeCols)

def firstCells {g n d l : ℕ} (p : Fin g → Probe n d l) : Finset (Cell n) :=
  univ.biUnion fun i => block (p i)

def secondCells {g n k : ℕ} (p : Fin g → Emp n k) : Finset (Cell n) :=
  univ.biUnion fun i => lines (p i).rows (p i).cols

private theorem support_self {n k : ℕ} (a : Fin k → Fin n) (i : Fin k) :
    a i ∈ support a := mem_image_of_mem a (mem_univ i)

theorem first_row {g n d l : ℕ} (p : Fin g → Probe n d l) (i : Fin g)
    (r : Fin d) (j : Fin n) : ((p i).smallRows r, j) ∈ firstCells p := by
  apply mem_biUnion.mpr ⟨i, mem_univ i, ?_⟩
  exact mem_union_left _ (mem_union_left _ (mem_product.mpr ⟨support_self _ _, mem_univ _⟩))

theorem first_col {g n d l : ℕ} (p : Fin g → Probe n d l) (i : Fin g)
    (j : Fin n) (c : Fin d) : (j, (p i).smallCols c) ∈ firstCells p := by
  apply mem_biUnion.mpr ⟨i, mem_univ i, ?_⟩
  exact mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨mem_univ _, support_self _ _⟩))

theorem first_rect {g n d l : ℕ} (p : Fin g → Probe n d l) (i : Fin g)
    (r c : Fin l) : ((p i).largeRows r, (p i).largeCols c) ∈ firstCells p := by
  apply mem_biUnion.mpr ⟨i, mem_univ i, ?_⟩
  exact mem_union_right _ (mem_product.mpr ⟨support_self _ _, support_self _ _⟩)

theorem second_row {g n k : ℕ} (p : Fin g → Emp n k) (i : Fin g)
    (r : Fin k) (j : Fin n) : ((p i).rows r, j) ∈ secondCells p := by
  apply mem_biUnion.mpr ⟨i, mem_univ i, ?_⟩
  exact mem_union_left _ (mem_product.mpr ⟨support_self _ _, mem_univ _⟩)

theorem second_col {g n k : ℕ} (p : Fin g → Emp n k) (i : Fin g)
    (j : Fin n) (c : Fin k) : (j, (p i).cols c) ∈ secondCells p := by
  apply mem_biUnion.mpr ⟨i, mem_univ i, ?_⟩
  exact mem_union_right _ (mem_product.mpr ⟨mem_univ _, support_self _ _⟩)

private theorem support_card {n k : ℕ} (a : Fin k → Fin n) :
    (support a).card ≤ k := by simpa [support] using (card_image_le (f := a) (s := univ))

private theorem lines_card {n k : ℕ} (r c : Fin k → Fin n) :
    (lines r c).card ≤ 2*n*k := by
  calc
    _ ≤ (support r).card*n + n*(support c).card := by
      simpa [lines] using card_union_le (support r ×ˢ (univ : Finset (Fin n)))
        ((univ : Finset (Fin n)) ×ˢ support c)
    _ ≤ k*n+n*k := Nat.add_le_add (Nat.mul_le_mul_right _ (support_card r))
      (Nat.mul_le_mul_left _ (support_card c))
    _ = _ := by ring

theorem firstCells_card {g n d l : ℕ} (p : Fin g → Probe n d l) :
    (firstCells p).card ≤ g*(2*n*d+l*l) := by
  apply (card_biUnion_le_card_mul univ (fun i => block (p i)) (2*n*d+l*l) ?_).trans
  · simp
  intro i _
  apply (card_union_le _ _).trans
  rw [card_product]
  exact Nat.add_le_add (lines_card _ _) (Nat.mul_le_mul (support_card _) (support_card _))

theorem secondCells_card {g n k : ℕ} (p : Fin g → Emp n k) :
    (secondCells p).card ≤ g*(2*n*k) := by
  apply (card_biUnion_le_card_mul univ (fun i => lines (p i).rows (p i).cols)
    (2*n*k) (fun _ _ => lines_card _ _)).trans
  simp

end BinaryReduction.FrontTwoBatch
