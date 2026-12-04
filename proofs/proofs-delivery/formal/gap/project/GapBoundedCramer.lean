import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic

/-! A tight active integer system with entries in {-1,0,1} gives a
factorial upper bound on the denominator of each feasible coordinate.
The right-hand side may contain arbitrary integers. -/
namespace Paper01.GapBoundedCramer
open Finset Matrix
variable {J : Type*} [Fintype J] [DecidableEq J]

theorem det_bound (A : Matrix J J ℤ) (ha : ∀ i j, |A i j| ≤ 1) :
    A.det.natAbs ≤ (Fintype.card J).factorial := by
  classical
  have summand (σ : Equiv.Perm J) :
      |(Equiv.Perm.sign σ) • ∏ i, A (σ i) i| ≤ 1 := by
    have hprod : |∏ i, A (σ i) i| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one (fun i _ => abs_nonneg _) (fun i _ => ha (σ i) i)
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
      simpa [h, Units.smul_def] using hprod
  have hsize : |A.det| ≤ (((Fintype.card J).factorial : ℕ) : ℤ) := by
    rw [Matrix.det_apply]
    calc
      _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : Equiv.Perm J, (1 : ℤ) := Finset.sum_le_sum (fun i _ => summand i)
      _ = _ := by simp [Fintype.card_perm]
  rw [← Int.natCast_natAbs] at hsize
  exact_mod_cast hsize

theorem coordinate_identity (A : Matrix J J ℤ) (b : J → ℤ) (x : J → ℝ)
    (h : ((Int.castRingHom ℝ).mapMatrix A).mulVec x = fun i => (b i : ℝ)) (j : J) :
    (A.det : ℝ) * x j = ((A.adjugate.mulVec b j : ℤ) : ℝ) := by
  let f := Int.castRingHom ℝ
  let M := f.mapMatrix A
  have hh : M.adjugate.mulVec (M.mulVec x) =
      M.adjugate.mulVec (fun i => (b i : ℝ)) := congrArg M.adjugate.mulVec h
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hh
  have hmap : (A.det : ℝ) = M.det := f.map_det A
  have adj : M.adjugate = f.mapMatrix A.adjugate := (f.map_adjugate A).symm
  have point := congrFun hh j
  change M.det * x j = _ at point
  rw [← hmap, adj] at point
  convert point using 1
  simp [f, Matrix.mulVec, dotProduct]

theorem coordinate (A : Matrix J J ℤ) (b : J → ℤ) (x : J → ℝ) (j : J)
    (ha : ∀ i k, |A i k| ≤ 1) (hn : A.det ≠ 0)
    (h : ((Int.castRingHom ℝ).mapMatrix A).mulVec x = fun i => (b i : ℝ))
    (hx : x j ∈ Set.Icc (0 : ℝ) 1) :
    ∃ p q : ℕ, 0 < q ∧ p ≤ q ∧ q ≤ (Fintype.card J).factorial ∧ x j = (p : ℝ) / q := by
  let z := A.adjugate.mulVec b j
  have idn : (A.det : ℝ) * x j = (z : ℝ) := coordinate_identity A b x h j
  have castAbs (k : ℤ) : (k.natAbs : ℝ) = |(k : ℝ)| := by
    calc
      _ = (((k.natAbs : ℤ) : ℝ)) := by simp
      _ = ((|k| : ℤ) : ℝ) := congrArg (fun t : ℤ => (t : ℝ)) (Int.natCast_natAbs k)
      _ = _ := Int.cast_abs
  have hq : 0 < A.det.natAbs := Int.natAbs_pos.mpr hn
  have dpos : (0 : ℝ) < A.det.natAbs := by exact_mod_cast hq
  have hmul := congrArg abs idn
  rw [abs_mul, abs_of_nonneg hx.1, ← castAbs, ← castAbs] at hmul
  have leq : (z.natAbs : ℝ) ≤ A.det.natAbs := by
    rw [← hmul]
    simpa using mul_le_mul_of_nonneg_left hx.2 dpos.le
  refine ⟨z.natAbs, A.det.natAbs, hq, by exact_mod_cast leq, det_bound A ha, ?_⟩
  apply (eq_div_iff dpos.ne').2
  simpa [mul_comm] using hmul

#print axioms det_bound
#print axioms coordinate_identity
#print axioms coordinate
end Paper01.GapBoundedCramer
