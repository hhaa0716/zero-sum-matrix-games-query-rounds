import SparseBaseline
import Mathlib.Data.Real.Basic

/-! For a rational matrix, the row and column baselines are allowed to
be arbitrary reals. Above the full-table fallback size one can choose
rational representatives with exactly the same residuals. -/

namespace Paper01.Upper.Baseline

open Finset
variable {n d : ℕ}

structure RealSparse (A : Matrix n) (d : ℕ) where
  b : Fin n → ℝ
  c : Fin n → ℝ
  E : Fin n → Fin n → ℝ
  entry : ∀ i j, (A i j : ℝ) = b i + c j + E i j
  in_unit : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1
  row_degree : ∀ i, (univ.filter fun j => E i j ≠ 0).card ≤ d
  col_degree : ∀ j, (univ.filter fun i => E i j ≠ 0).card ≤ d

theorem RealSparse.normalized {A : Matrix n} (s : RealSparse A d)
    (hn : 2*d < n) (ref : Fin n) :
    ∃ r : Sparse A d, (∀ i, (r.b i : ℝ) = s.b i - s.b ref) ∧
      (∀ j, (r.c j : ℝ) = s.c j + s.b ref) ∧
      (∀ i j, (r.E i j : ℝ) = s.E i j) := by
  classical
  have bRat (i : Fin n) : ∃ u : ℚ, (u : ℝ) = s.b i - s.b ref := by
    let X := univ.filter fun j => s.E i j ≠ 0
    let Y := univ.filter fun j => s.E ref j ≠ 0
    have hx : X.card ≤ d := s.row_degree i
    have hy : Y.card ≤ d := s.row_degree ref
    have hu := card_union_le X Y
    have hlt : (X ∪ Y).card < (univ : Finset (Fin n)).card := by
      simp only [card_univ, Fintype.card_fin]; omega
    obtain ⟨j, _, hj⟩ := exists_mem_notMem_of_card_lt_card hlt
    have hz : s.E i j = 0 := by
      by_contra h; exact hj (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩))
    have hz' : s.E ref j = 0 := by
      by_contra h; exact hj (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩))
    refine ⟨A i j - A ref j, ?_⟩
    rw [Rat.cast_sub, s.entry, s.entry, hz, hz']
    ring
  choose bQ hb using bRat
  have cRat (j : Fin n) : ∃ u : ℚ, (u : ℝ) = s.c j + s.b ref := by
    let X := univ.filter fun i => s.E i j ≠ 0
    have hx : X.card ≤ d := s.col_degree j
    have hlt : X.card < (univ : Finset (Fin n)).card := by
      simp only [card_univ, Fintype.card_fin]; omega
    obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card hlt
    have hz : s.E i j = 0 := by
      by_contra h; exact hi (mem_filter.mpr ⟨mem_univ _, h⟩)
    refine ⟨A i j - bQ i, ?_⟩
    rw [Rat.cast_sub, s.entry, hb, hz]
    ring
  choose cQ hc using cRat
  let eQ (i j : Fin n) : ℚ := A i j - bQ i - cQ j
  have he (i j : Fin n) : (eQ i j : ℝ) = s.E i j := by
    simp only [eQ, Rat.cast_sub, s.entry, hb, hc]
    ring
  have nz (i j : Fin n) : eQ i j ≠ 0 ↔ s.E i j ≠ 0 := by
    rw [← he]
    simp
  refine ⟨{b := bQ, c := cQ, E := eQ, in_unit := s.in_unit,
           entry := ?_, row_degree := ?_, col_degree := ?_}, hb, hc, he⟩
  · intro i j
    dsimp [eQ]
    ring
  · intro i
    simpa only [nz] using s.row_degree i
  · intro j
    simpa only [nz] using s.col_degree j

#print axioms RealSparse.normalized

end Paper01.Upper.Baseline
