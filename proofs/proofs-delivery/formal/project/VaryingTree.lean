import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! A finite randomized tree whose outcome alphabet and total conditional
failure allowance may both vary from one stage to the next. -/
namespace Paper01.Upper.VaryingTree

open Finset
open scoped Classical
noncomputable section

variable {X : Type*} {S : ℕ → Type*} [∀ j, Fintype (S j)]

def probability (weight : (j : ℕ) → X → S j → ℝ) (step : (j : ℕ) → X → S j → X)
    (event : X → Prop) : ℕ → ℕ → X → ℝ
  | 0, _, x => if event x then 1 else 0
  | k+1, t, x => ∑ a, weight t x a * probability weight step event k (t+1) (step t x a)

theorem in_unit (weight : (j : ℕ) → X → S j → ℝ) (step : (j : ℕ) → X → S j → X)
    (hn : ∀ j x a, 0 ≤ weight j x a) (ht : ∀ j x, ∑ a, weight j x a = 1)
    (event : X → Prop) (k t : ℕ) (x : X) :
    probability weight step event k t x ∈ Set.Icc (0:ℝ) 1 := by
  induction k generalizing t x with
  | zero => simp only [probability]; split <;> simp
  | succ k ih =>
    constructor
    · exact sum_nonneg fun a _ => mul_nonneg (hn _ _ a) (ih _ _).1
    · exact (sum_le_sum (fun a _ => mul_le_of_le_one_right (hn t x a) (ih _ _).2)).trans (ht t x).le

/-- A complete tree has unit mass even when a stage's local law changes
with earlier outcomes or the outcome space differs across stages. -/
theorem total (weight : (j : ℕ) → X → S j → ℝ) (step : (j : ℕ) → X → S j → X)
    (ht : ∀ j x, ∑ a, weight j x a = 1) (k t : ℕ) (x : X) :
    probability weight step (fun _ => True) k t x = 1 := by
  induction k generalizing t x with
  | zero => simp [probability]
  | succ k ih => simp only [probability, ih, mul_one, ht]

/-- The probability of terminal failure is at most the sum of the local
failure budgets. Only states with good prefixes have to satisfy a local
success guarantee. All branch distributions are conditional on the state. -/
theorem first_failure (weight : (j : ℕ) → X → S j → ℝ) (step : (j : ℕ) → X → S j → X)
    (hn : ∀ j x a, 0 ≤ weight j x a) (ht : ∀ j x, ∑ a, weight j x a = 1)
    (good : ℕ → X → Prop) (event : X → Prop) (T : ℕ) (ξ : ℕ → ℝ)
    (hξ : ∀ j < T, 0 ≤ ξ j)
    (localBound : ∀ j < T, ∀ x, good j x →
      ∑ a ∈ univ.filter (fun a => ¬ good (j+1) (step j x a)), weight j x a ≤ ξ j)
    (terminal : ∀ x, good T x → ¬ event x) (x₀ : X) (h₀ : good 0 x₀) :
    probability weight step event T 0 x₀ ≤ ∑ j ∈ range T, ξ j := by
  let remaining (t : ℕ) := (∑ j ∈ range T, ξ j) - ∑ j ∈ range t, ξ j
  have remaining_nonneg {t : ℕ} (h : t ≤ T) : 0 ≤ remaining t := by
    apply sub_nonneg.mpr
    apply sum_le_sum_of_subset_of_nonneg (range_mono h)
    exact fun j hj _ => hξ j (mem_range.mp hj)
  have splitBudget (t : ℕ) : remaining t = remaining (t+1) + ξ t := by
    simp only [remaining, sum_range_succ]
    linarith
  have more : ∀ k t : ℕ, t+k = T → ∀ x, good t x →
      probability weight step event k t x ≤ remaining t := by
    intro k
    induction k with
    | zero =>
      intro t eq x hx
      have : t = T := by omega
      subst t
      simp [probability, terminal x hx, remaining]
    | succ k ih =>
      intro t eq x hx
      have hb := localBound t (by omega) x hx
      have hr := remaining_nonneg (t := t+1) (by omega)
      calc
        _ ≤ ∑ a, (weight t x a * remaining (t+1) +
            if ¬ good (t+1) (step t x a) then weight t x a else 0) := by
          apply sum_le_sum
          intro a _
          by_cases ha : good (t+1) (step t x a)
          · simp only [ha, not_true_eq_false, if_false, add_zero]
            exact mul_le_mul_of_nonneg_left (ih (t+1) (by omega) _ ha) (hn t x a)
          · simp only [ha, not_false_eq_true, if_true]
            have hu := (in_unit weight step hn ht event k (t+1) (step t x a)).2
            linarith [mul_le_of_le_one_right (hn t x a) hu, mul_nonneg (hn t x a) hr]
        _ ≤ _ := by
          rw [sum_add_distrib, ← sum_mul, ht, one_mul, ← sum_filter, splitBudget t]
          exact add_le_add_right hb _
  simpa [remaining] using more T 0 (by omega) x₀ h₀

#print axioms first_failure
end
end Paper01.Upper.VaryingTree
