import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Finite averaging for the sparse noise table. Cells in the designated set
contribute one half on a hit and one otherwise. All other cells are unrestricted. -/

namespace Paper01.Full201.Noise
open Finset
open scoped Classical

private theorem one_cell {d : ℕ} [NeZero d] :
    (∑ a : Fin d, if a.val = 0 then (1/2:ℝ) else 1) =
      (d:ℝ) * (1-1/(2*(d:ℝ))) := by
  have pointwise (a : Fin d) :
      (if a.val = 0 then (1/2:ℝ) else 1) =
        1 - (if a = 0 then (1/2:ℝ) else 0) := by
    by_cases h : a = 0 <;> norm_num [Fin.val_eq_zero_iff, h]
  simp_rw [pointwise, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hd : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  field_simp

/-- Exact sum of the Laplace weights over all equally likely finite tables. -/
theorem sum_laplace {Cell : Type*} [Fintype Cell] [DecidableEq Cell] {d : ℕ} [NeZero d]
    (S : Finset Cell) :
    (∑ z : Cell → Fin d, ∏ q ∈ S, (if (z q).val = 0 then (1/2:ℝ) else 1)) =
      (Fintype.card (Cell → Fin d) : ℝ) * (1-1/(2*(d:ℝ)))^S.card := by
  let f (q : Cell) (a : Fin d) : ℝ := if q ∈ S then (if a.val = 0 then 1/2 else 1) else 1
  have factor (q : Cell) : (∑ a, f q a) =
      (d:ℝ) * (if q ∈ S then (1-1/(2*(d:ℝ))) else 1) := by
    by_cases hq : q ∈ S
    · simpa [f, hq] using (one_cell (d:=d))
    · simp [f, hq]
  calc
    _ = ∑ z : Cell → Fin d, ∏ q, f q (z q) := by simp [f]
    _ = ∏ q, ∑ a, f q a := (Fintype.prod_sum f).symm
    _ = ∏ q : Cell, ((d:ℝ) * (if q ∈ S then (1-1/(2*(d:ℝ))) else 1)) := by
      simp only [factor]
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_ite_mem_eq S (fun _ => (1-1/(2*(d:ℝ))))]
      simp

#print axioms sum_laplace
end Paper01.Full201.Noise
