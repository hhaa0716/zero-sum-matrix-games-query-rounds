import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic

/-! A concrete low-rank case with two paid batches. Query a column and take
a maximum; next query that row and take a minimum. Keep the original column
if its maximum was zero. The indices need not be unique. -/

namespace RankCheck.RankOne

open Matrix

theorem rectangle_identity {U V : Type*} [Fintype V] (A : Matrix U V ℝ)
    (hr : A.rank ≤ 1) (i u : U) (j v : V) :
    A i j * A u v = A i v * A u j := by
  classical
  let r : Fin 2 → U := ![i, u]
  let c : Fin 2 → V := ![j, v]
  let B := A.submatrix r c
  have hd : B.det = 0 := by
    by_contra h
    have hu := B.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr h)
    have hle : B.rank ≤ A.rank := A.rank_submatrix_le r c
    rw [B.rank_of_isUnit hu, Fintype.card_fin] at hle
    omega
  rw [Matrix.det_fin_two] at hd
  exact sub_eq_zero.mp hd

theorem solve_correct {U V : Type*} [Fintype V] (A : Matrix U V ℝ)
    (nonneg : ∀ i j, 0 ≤ A i j) (hr : A.rank ≤ 1) (j₀ : V) (i : U) (j : V)
    (hi : ∀ u, A u j₀ ≤ A i j₀) (hj : ∀ v, A i j ≤ A i v) :
    let c := if A i j₀ = 0 then j₀ else j
    (∀ u, A u c ≤ A i c) ∧ (∀ v, A i c ≤ A i v) := by
  classical
  dsimp only
  by_cases hz : A i j₀ = 0
  · simp only [if_pos hz]
    exact ⟨hi, fun v => hz ▸ nonneg i v⟩
  · simp only [if_neg hz]
    refine ⟨fun u => ?_, hj⟩
    have hp := lt_of_le_of_ne (nonneg i j₀) (Ne.symm hz)
    apply le_of_mul_le_mul_left (a := A i j₀) _ hp
    rw [rectangle_identity A hr i u j₀ j, mul_comm (A i j₀)]
    exact mul_le_mul_of_nonneg_left (hi u) (nonneg i j)

end RankCheck.RankOne
