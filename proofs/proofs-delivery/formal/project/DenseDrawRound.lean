import DrawApplications
import DenseLocalLaw

/-! A complete dense round samples columns, then samples rows and columns
from the LP strategies selected after the first replies. The node uses
exactly the integer sample counts costed in `DenseCounts`. -/
namespace Paper01.DenseDrawRound

open Finset DrawCounts DrawApplications DenseLocalLaw SamplingHit
open Upper.DenseTransfer Upper.IntervalSolver
open scoped Classical BigOperators

theorem empiricalDraws_pos {n : ℕ} [NeZero n] {δ ξ : ℝ}
    (hδ : 0 < δ) (hξ : 0 < ξ) (hξ' : ξ < 1) : 0 < empiricalDraws n δ ξ :=
  (positive_draws (k := 0) (NeZero.pos n) zero_lt_one hδ zero_lt_one hξ hξ').2.2

theorem counted_cover {n : ℕ} [NeZero n]
    (A : Fin n → Fin n → ℝ) (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j) (pt : ∑ j, p j = 1)
    {D δ ξ : ℝ} (hD : 0 < D) (hδ : 0 < δ) (hξ : 0 < ξ) (hξ' : ξ < 1) :
    ColumnSampling.failureMass (columnDraws n (netSize n δ) D δ ξ) p
      (fun w => ColumnCover A (Set.range w) (fun j => D*p j) δ) ≤ ξ := by
  simpa only [← ColumnSampling.covers_iff_transfer] using columns A hA p hp pt hD hδ hξ hξ'

/-- Column coverage and both empirical estimates hold jointly with
failure probability at most 3ξ. The mixed strategies may be arbitrary
functions of the realized first draw. -/
theorem counted_triple_failure {n : ℕ} [NeZero n]
    (A : Fin n → Fin n → ℝ) (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (known : Set (Fin n)) (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j) (pt : ∑ j, p j = 1)
    (D δ ξ : ℝ) (hD : 0 < D) (hδ : 0 < δ) (hξ : 0 < ξ) (hξ' : ξ < 1)
    (x y : (Fin (columnDraws n (netSize n δ) D δ ξ) → Fin n) → Mix (Fin n)) :
    ∑ w, drawWeight p w *
      (∑ r ∈ univ.filter (fun r => ¬RoundGood (empiricalDraws_pos (n := n) hδ hξ hξ')
          A known p D δ x y w r), secondaryWeight x y w r) ≤ 3*ξ := by
  have budget := empirical_budget (NeZero.pos n) hδ hξ
  have clip := counted_cover A hA p hp pt hD hδ hξ hξ'
  exact triple_failure_of_cover A hA known p hp pt D δ ξ hδ hξ
    (empiricalDraws_pos (n := n) hδ hξ hξ') clip x y (by simpa using budget) (by simpa using budget)

#print axioms counted_triple_failure

/-- The same estimate in the single-product-space representation used by
adaptive histories. -/
theorem counted_flat_failure {n : ℕ} [NeZero n]
    (A : Fin n → Fin n → ℝ) (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (known : Set (Fin n)) (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j) (pt : ∑ j, p j = 1)
    (D δ ξ : ℝ) (hD : 0 < D) (hδ : 0 < δ) (hξ : 0 < ξ) (hξ' : ξ < 1)
    (x y : (Fin (columnDraws n (netSize n δ) D δ ξ) → Fin n) → Mix (Fin n)) :
    ∑ w ∈ univ.filter (fun w : (Fin (columnDraws n (netSize n δ) D δ ξ) → Fin n) ×
         ((Fin (empiricalDraws n δ ξ) → Fin n) × (Fin (empiricalDraws n δ ξ) → Fin n)) =>
         ¬RoundGood (empiricalDraws_pos (n := n) hδ hξ hξ')
          A known p D δ x y w.1 w.2), weight p x y w ≤ 3*ξ := by
  have budget := empirical_budget (NeZero.pos n) hδ hξ
  exact flat_failure_of_cover A hA known p hp pt D δ ξ hδ hξ
    (empiricalDraws_pos (n := n) hδ hξ hξ') (counted_cover A hA p hp pt hD hδ hξ hξ') x y
    (by simpa using budget) (by simpa using budget)

#print axioms counted_flat_failure

end Paper01.DenseDrawRound
