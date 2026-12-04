import DensePotential
import SparseMass

/-! Both center-selection objectives in §§3 and 6 have finitely many
coordinate hinges with rational breakpoints. Their real-valued expressions
here are the original algorithmic objectives. -/

namespace Paper01.RationalCenters
open Finset

def densePick {J : Type*} (L : ℕ) (k : J × Fin (L+1)) : J := k.1
def denseThreshold {J : Type*} (L : ℕ) (k : J × Fin (L+1)) : ℚ := (2:ℚ)⁻¹ ^ k.2.val

theorem dense_objective {J : Type*} [Fintype J] (L : ℕ) (x : J → ℝ) :
    DensePotential.potential L x =
      ∑ k : J × Fin (L+1), max (x (densePick L k) - (denseThreshold L k : ℝ)) 0 := by
  simp only [DensePotential.potential, Fintype.sum_prod_type, densePick, denseThreshold,
    Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat, ← Fin.sum_univ_eq_sum_range]

def sparsePick {J : Type*} (F : Finset J) (k : F) : J := k.val
def sparseThreshold {J : Type*} (F : Finset J) (τ : ℚ) (_k : F) : ℚ := τ

theorem sparse_objective {J : Type*} [DecidableEq J] (F : Finset J) (τ : ℚ) (x : J → ℝ) :
    SparseMass.objective F (τ : ℝ) x =
      ∑ k : F, max (x (sparsePick F k) - (sparseThreshold F τ k : ℝ)) 0 := by
  change ∑ j ∈ F, max (x j - (τ:ℝ)) 0 = ∑ k : F, max (x k.val - (τ:ℝ)) 0
  exact (F.sum_attach (fun j => max (x j - (τ:ℝ)) 0)).symm

#print axioms dense_objective
#print axioms sparse_objective
end Paper01.RationalCenters
