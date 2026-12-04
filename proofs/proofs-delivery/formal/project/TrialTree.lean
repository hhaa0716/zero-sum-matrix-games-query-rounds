import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Exact probability of a terminal event in a finite, history-dependent
randomized algorithm. A branch law can depend on the whole current state;
the tree does not assume independent failures or exchangeable states. -/
namespace Paper01.Upper.TrialTree

open Finset
open scoped Classical
noncomputable section

variable {X S : Type*} [Fintype S]

def probability (weight : ℕ → X → S → ℝ) (step : ℕ → X → S → X)
    (event : X → Prop) : ℕ → ℕ → X → ℝ
  | 0, _, x => if event x then 1 else 0
  | k+1, t, x => ∑ a, weight t x a * probability weight step event k (t+1) (step t x a)

theorem in_unit (weight : ℕ → X → S → ℝ) (step : ℕ → X → S → X)
    (hn : ∀ t x a, 0 ≤ weight t x a) (ht : ∀ t x, ∑ a, weight t x a = 1)
    (event : X → Prop) (k t : ℕ) (x : X) :
    probability weight step event k t x ∈ Set.Icc (0:ℝ) 1 := by
  induction k generalizing t x with
  | zero => simp only [probability]; split <;> simp
  | succ k ih =>
    constructor
    · exact sum_nonneg fun a _ => mul_nonneg (hn _ _ a) (ih _ _).1
    · apply le_trans _ (ht t x).le
      exact sum_le_sum fun a _ => mul_le_of_le_one_right (hn _ _ a) (ih _ _).2

/-- If every successful prefix continues with probability at least 1-ξ,
and a completely successful path guarantees the terminal specification, the
actual leaf output fails with probability at most T ξ. -/
theorem first_failure (weight : ℕ → X → S → ℝ) (step : ℕ → X → S → X)
    (hn : ∀ t x a, 0 ≤ weight t x a) (ht : ∀ t x, ∑ a, weight t x a = 1)
    (good : ℕ → X → Prop) (event : X → Prop) (T : ℕ) (ξ : ℝ) (hξ : 0 ≤ ξ)
    (localBound : ∀ j < T, ∀ x, good j x →
      ∑ a ∈ univ.filter (fun a => ¬ good (j+1) (step j x a)), weight j x a ≤ ξ)
    (terminal : ∀ x, good T x → ¬ event x) (x₀ : X) (h₀ : good 0 x₀) :
    probability weight step event T 0 x₀ ≤ (T:ℝ)*ξ := by
  suffices more : ∀ k t : ℕ, t + k = T → ∀ x, good t x →
      probability weight step event k t x ≤ (k:ℝ)*ξ from more T 0 (by omega) x₀ h₀
  intro k
  induction k with
  | zero =>
    intro t eq x hx
    have : t = T := by omega
    subst t
    simp [probability, terminal x hx]
  | succ k ih =>
    intro t eq x hx
    have bound := localBound t (by omega) x hx
    have rem : 0 ≤ (k:ℝ)*ξ := mul_nonneg (Nat.cast_nonneg k) hξ
    calc
      _ ≤ ∑ a, (weight t x a * ((k:ℝ)*ξ) +
          if ¬ good (t+1) (step t x a) then weight t x a else 0) := by
        apply sum_le_sum
        intro a _
        by_cases ha : good (t+1) (step t x a)
        · simp only [ha, not_true_eq_false, if_false, add_zero]
          exact mul_le_mul_of_nonneg_left (ih (t+1) (by omega) _ ha) (hn t x a)
        · simp only [ha, not_false_eq_true, if_true]
          have he := (in_unit weight step hn ht event k (t+1) (step t x a)).2
          linarith [mul_le_of_le_one_right (hn t x a) he, mul_nonneg (hn t x a) rem]
      _ ≤ _ := by
        rw [sum_add_distrib, ← sum_mul, ht, one_mul, ← sum_filter]
        push_cast
        linarith

#print axioms first_failure
end
end Paper01.Upper.TrialTree
