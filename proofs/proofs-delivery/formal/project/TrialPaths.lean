import TrialTree
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic

/-! An explicit finite path space for a history-dependent sampling tree.
Outcomes of an inner stage can be used as single, enumerable branches of an
outer tree. The weights are products of the actual conditional branch laws.
A terminal failure or early return can be represented by an absorbing state. -/

namespace Paper01.Upper.TrialPaths
open Finset
open scoped Classical
noncomputable section

variable {X S : Type*}

def leaf (step : ℕ → X → S → X) {k : ℕ} (t : ℕ) (x : X) (w : Fin k → S) : X :=
  match k with
  | 0 => x
  | k+1 => leaf step (k:=k) (t+1) (step t x (w 0)) (fun i => w i.succ)

def pathWeight (weight : ℕ → X → S → ℝ) (step : ℕ → X → S → X)
    {k : ℕ} (t : ℕ) (x : X) (w : Fin k → S) : ℝ :=
  match k with
  | 0 => 1
  | k+1 => weight t x (w 0) *
      pathWeight weight step (k:=k) (t+1) (step t x (w 0)) (fun i => w i.succ)

theorem nonneg (weight : ℕ → X → S → ℝ) (step : ℕ → X → S → X)
    (hn : ∀ t x a, 0 ≤ weight t x a) {k : ℕ} (t : ℕ) (x : X) (w : Fin k → S) :
    0 ≤ pathWeight weight step t x w := by
  induction k generalizing t x with
  | zero => exact zero_le_one
  | succ k ih => exact mul_nonneg (hn _ _ _) (ih _ _ _)

variable [Fintype S]

theorem path_sum_succ {k : ℕ} (f : (Fin (k+1) → S) → ℝ) :
    ∑ w, f w = ∑ a : S, ∑ u : Fin k → S, f (Fin.cons a u) := by
  let e : S × (Fin k → S) ≃ (Fin (k+1) → S) := {
    toFun := fun p => Fin.cons p.1 p.2
    invFun := fun w => (w 0, fun i => w i.succ)
    left_inv := fun ⟨a,u⟩ => by simp
    right_inv := fun w => by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
  }
  rw [← e.sum_comp f, Fintype.sum_prod_type]
  rfl

theorem total (weight : ℕ → X → S → ℝ) (step : ℕ → X → S → X)
    (ht : ∀ t x, ∑ a, weight t x a = 1) (k t : ℕ) (x : X) :
    ∑ w : Fin k → S, pathWeight weight step t x w = 1 := by
  induction k generalizing t x with
  | zero => simp [pathWeight]
  | succ k ih =>
    rw [path_sum_succ]
    simp only [pathWeight, Fin.cons_zero, Fin.cons_succ, ← mul_sum, ih, mul_one, ht]

theorem event_eq (weight : ℕ → X → S → ℝ) (step : ℕ → X → S → X)
    (event : X → Prop) (k t : ℕ) (x : X) :
    ∑ w ∈ univ.filter (fun w : Fin k → S => event (leaf step t x w)),
      pathWeight weight step t x w = TrialTree.probability weight step event k t x := by
  classical
  simp only [sum_filter]
  induction k generalizing t x with
  | zero => by_cases h : event x <;> simp [leaf, pathWeight, TrialTree.probability, h]
  | succ k ih =>
    rw [path_sum_succ]
    simp only [leaf, pathWeight, Fin.cons_zero, Fin.cons_succ, TrialTree.probability]
    apply sum_congr rfl
    intro a _
    rw [← ih, mul_sum]
    apply sum_congr rfl
    intro u _
    split <;> simp_all

omit [Fintype S] in
theorem absorbing (step : ℕ → X → S → X) (x : X) (frozen : ∀ t a, step t x a = x)
    {k : ℕ} (t : ℕ) (w : Fin k → S) : leaf step t x w = x := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih => simpa only [leaf, frozen] using ih (t+1) (fun i => w i.succ)

#print axioms total
#print axioms event_eq

end
end Paper01.Upper.TrialPaths
