import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Real.Basic

/-! Finite expectations under the product of the same one-coordinate weights.
The first-coordinate expansion also applies to arbitrary functions of the whole tape. -/

namespace Paper01.GapRadProduct
open Finset

variable {α : Type*} [Fintype α]

noncomputable def mean (w : α → ℝ) {k : ℕ} (f : (Fin k → α) → ℝ) : ℝ :=
  ∑ a, (∏ j, w (a j)) * f a

theorem mean_cons (w : α → ℝ) {k : ℕ} (f : (Fin (k + 1) → α) → ℝ) :
    mean w f = ∑ x, w x * mean w (fun tail => f (Fin.cons x tail)) := by
  classical
  let e := Fin.consEquiv (n := k) (fun _ => α)
  calc
    mean w f = ∑ p : α × (Fin k → α), (∏ j, w (e p j)) * f (e p) :=
      (Fintype.sum_equiv e _ _ fun _ => rfl).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro x _
      rw [mean, mul_sum]
      apply sum_congr rfl
      intro a _
      change (∏ j, w ((Fin.cons x a : Fin (k + 1) → α) j)) * f (Fin.cons x a) = _
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, mul_assoc]

theorem mean_zero_dim (w : α → ℝ) (f : (Fin 0 → α) → ℝ) :
    mean w f = f Fin.elim0 := by
  classical
  simp only [mean, Fintype.prod_empty, one_mul]
  exact Fintype.sum_subsingleton f Fin.elim0

theorem mean_const (w : α → ℝ) {k : ℕ} (hs : ∑ x, w x = 1) (c : ℝ) :
    mean w (fun _ : Fin k → α => c) = c := by
  induction k with
  | zero => exact mean_zero_dim _ _
  | succ k ih =>
    rw [mean_cons]
    simp only [ih, ← sum_mul, hs, one_mul]

theorem mean_mono (w : α → ℝ) {k : ℕ} (hw : ∀ x, 0 ≤ w x)
    {f g : (Fin k → α) → ℝ} (h : ∀ a, f a ≤ g a) : mean w f ≤ mean w g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (prod_nonneg fun j _ => hw (a j))

theorem mean_sub (w : α → ℝ) {k : ℕ} (f g : (Fin k → α) → ℝ) :
    mean w (fun a => f a - g a) = mean w f - mean w g := by
  simp only [mean, mul_sub, sum_sub_distrib]

theorem mean_mul_left (w : α → ℝ) {k : ℕ} (c : ℝ) (f : (Fin k → α) → ℝ) :
    mean w (fun a => c * f a) = c * mean w f := by
  simp only [mean, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Taking expectations over the common tail preserves a uniform one-sided difference. -/
theorem mean_sub_le (w : α → ℝ) {k : ℕ} (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1)
    {f g : (Fin k → α) → ℝ} {c : ℝ} (h : ∀ a, f a - g a ≤ c) :
    mean w f - mean w g ≤ c := by
  rw [← mean_sub]
  exact (mean_mono w hw h).trans_eq (mean_const w hs c)

end Paper01.GapRadProduct
