import GapRadListProduct
import Mathlib.Algebra.BigOperators.Fin

/-! The symmetrization bound in the explicit product measure on finite sample tapes. -/
namespace Paper01.GapRadGhost

open Paper01.GapRadSign (maximum meanMax le_maximum)
open Paper01.GapRadProduct (mean mean_mono mean_const mean_mul_left iid_eq_mean)
open scoped BigOperators

variable {X T : Type*} [Fintype X] [Fintype T] [Nonempty T]

/-- Product-law form of the iid symmetrization inequality for unnormalized centered sums. -/
theorem product_symmetrization (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1)
    (g : X → T → ℝ) (k : ℕ) :
    mean p (fun z : Fin k → X => maximum (fun t => ∑ j, (mu p g t - g (z j) t))) ≤
      2 * mean p (fun z : Fin k → X => meanMax (List.ofFn (fun j => g (z j))) 0) := by
  have h := iid_symmetrization p hp h1 g k
  simp only [iid_eq_mean, List.map_ofFn, List.sum_ofFn] at h
  convert h using 2 <;> first | rfl | (funext z; congr 1; funext t; simp)

/-- A uniform upper bound on the conditional sign expectation bounds the expected maximum
of the population-minus-empirical sums, independently of the cardinality of the test class. -/
theorem product_centered_bound (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1)
    (g : X → T → ℝ) (k : ℕ) (C : ℝ)
    (bound : ∀ z : Fin k → X, meanMax (List.ofFn (fun j => g (z j))) 0 ≤ C) :
    mean p (fun z : Fin k → X => maximum (fun t => ∑ j, (mu p g t - g (z j) t))) ≤ 2 * C := by
  apply (product_symmetrization p hp h1 g k).trans
  have h := (mean_mono p hp bound).trans_eq (mean_const p h1 C)
  linarith

/-- Normalized form for a positive number of samples. -/
theorem product_normalized_bound (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1)
    (g : X → T → ℝ) (k : ℕ) (hk : 0 < k) (C : ℝ)
    (bound : ∀ z : Fin k → X, meanMax (List.ofFn (fun j => g (z j))) 0 ≤ C) :
    mean p (fun z : Fin k → X =>
      maximum (fun t => mu p g t - (∑ j, g (z j) t) / (k : ℝ))) ≤ 2 * C / (k : ℝ) := by
  have hkr : 0 < (k : ℝ) := by exact_mod_cast hk
  let S (z : Fin k → X) (t : T) := ∑ j, (mu p g t - g (z j) t)
  have point (z : Fin k → X) :
      maximum (fun t => mu p g t - (∑ j, g (z j) t) / (k : ℝ)) ≤
        (k : ℝ)⁻¹ * maximum (S z) := by
    apply Finset.sup'_le
    intro t _
    rw [mul_comm, ← div_eq_mul_inv]
    apply (le_div_iff₀ hkr).2
    rw [sub_mul, div_mul_cancel₀ _ hkr.ne', mul_comm]
    apply le_trans _ (le_maximum (S z) t)
    simp only [S, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, le_refl]
  have h := (mean_mono p hp point).trans_eq (mean_mul_left p _ _)
  apply h.trans
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (product_centered_bound p hp h1 g k C bound) (by positivity)

#print axioms product_normalized_bound
end Paper01.GapRadGhost
