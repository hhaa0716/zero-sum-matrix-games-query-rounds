import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.Tactic

namespace RankCheck

open scoped BigOperators

/-- Hadamard's determinant bound for a separate entry bound on each row.
The ambient Euclidean norm is used only inside the proof. -/
theorem gridHadamardRowBound {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (rowBound : Fin k → ℝ) (h₀ : ∀ i, 0 ≤ rowBound i)
    (hA : ∀ i j, |A i j| ≤ rowBound i) :
    |A.det| ≤ ∏ i, (Real.sqrt k * rowBound i) := by
  classical
  let v : Fin k → EuclideanSpace ℝ (Fin k) := fun i ↦ WithLp.toLp 2 (A i)
  let b := EuclideanSpace.basisFun (Fin k) ℝ
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hb : b.toBasis.toMatrix v = A.transpose := by
    ext i j
    rw [Module.Basis.toMatrix_apply, b.coe_toBasis_repr_apply]
    rfl
  have hv := b.toBasis.orientation.abs_volumeForm_apply_le v
  rw [b.toBasis.orientation.volumeForm_robust b rfl, Module.Basis.det_apply, hb,
      Matrix.det_transpose] at hv
  refine hv.trans <| Finset.prod_le_prod (fun i _ ↦ norm_nonneg (v i)) (fun i _ ↦ ?_)
  rw [EuclideanSpace.norm_eq]
  have hs : (∑ j, ‖v i j‖ ^ 2) ≤ (k : ℝ) * rowBound i ^ 2 := by
    calc
      _ ≤ ∑ _j : Fin k, rowBound i ^ 2 := Finset.sum_le_sum fun j _ ↦ by
        exact pow_le_pow_left₀ (abs_nonneg _) (hA i j) _
      _ = _ := by simp
  simpa [Real.sqrt_mul (Nat.cast_nonneg k), Real.sqrt_sq (h₀ i)] using Real.sqrt_le_sqrt hs

end RankCheck
