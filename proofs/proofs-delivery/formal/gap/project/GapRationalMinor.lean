import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Choose

/-! A full-column-rank integer matrix contains a nonsingular maximal minor, even when
the certificate of full column rank is stated over the reals. -/
namespace GapRationalMinor

open Matrix

theorem exists_int_minor {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (B : Matrix I J ℤ)
    (hker : ∀ y : J → ℝ, (∀ i, ∑ j, (B i j : ℝ) * y j = 0) → y = 0) :
    ∃ sel : J → I, (Matrix.of (fun i j => B (sel i) j)).det ≠ 0 := by
  classical
  let M := B.map (Int.castRingHom ℝ)
  have hinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot]
    apply LinearMap.ker_eq_bot'.2
    intro y hy
    exact hker y (fun i => congrFun hy i)
  have hdim : Module.finrank ℝ (Submodule.span ℝ (Set.range M.row)) = Fintype.card J := by
    rw [← M.rank_eq_finrank_span_row, Matrix.rank, LinearMap.finrank_range_of_inj hinj,
      Module.finrank_eq_card_basis (Pi.basisFun ℝ J)]
  obtain ⟨f, hrow, _, hli⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range M.row)
  choose sel hsel using hrow
  let e := Fintype.equivFinOfCardEq hdim.symm
  let T : Matrix J J ℤ := Matrix.of fun i j => B (sel (e i)) j
  let U := (Int.castRingHom ℝ).mapMatrix T
  have heq : U.row = f ∘ e := by
    funext i
    exact hsel (e i)
  have hu : IsUnit U := by
    apply Matrix.linearIndependent_rows_iff_isUnit.mp
    rw [heq]
    exact hli.comp e e.injective
  have hdet : U.det ≠ 0 := (U.isUnit_iff_isUnit_det.mp hu).ne_zero
  refine ⟨sel ∘ e, ?_⟩
  change T.det ≠ 0
  intro hz
  apply hdet
  have hc : (T.det : ℝ) = U.det := (Int.castRingHom ℝ).map_det T
  rw [← hc, hz, Int.cast_zero]

#print axioms exists_int_minor
end GapRationalMinor
