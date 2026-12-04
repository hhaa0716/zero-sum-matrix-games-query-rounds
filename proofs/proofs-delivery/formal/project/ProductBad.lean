import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! A union bound on an actual finite dependent product of finite mass
functions. The types at distinct coordinates need not have the same size. -/
namespace Paper01.ProductBad
open Finset
open scoped Classical

private theorem product_deficit {T : Type*} (m : T → ℝ) (unit : ∀ t, m t ∈ Set.Icc (0:ℝ) 1)
    (S : Finset T) : 1 - ∏ t ∈ S, m t ≤ ∑ t ∈ S, (1-m t) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert t S ht ih =>
    rw [prod_insert ht, sum_insert ht]
    have hP : (∏ i ∈ S, m i) ≤ 1 := Finset.prod_le_one (fun i _ => (unit i).1) (fun i _ => (unit i).2)
    nlinarith [mul_nonneg (sub_nonneg.mpr (unit t).2) (sub_nonneg.mpr hP)]

theorem union_bound {T : Type*} [Fintype T] {X : T → Type*} [∀ t, Fintype (X t)]
    (p : ∀ t, X t → ℝ) (p0 : ∀ t x, 0 ≤ p t x) (pt : ∀ t, ∑ x, p t x = 1)
    (good : ∀ t, X t → Prop) (ξ : ℝ)
    (localBound : ∀ t, ∑ x ∈ univ.filter (fun x => ¬ good t x), p t x ≤ ξ) :
    ∑ w ∈ univ.filter (fun w : ∀ t, X t => ¬∀ t, good t (w t)), (∏ t, p t (w t))
      ≤ Fintype.card T * ξ := by
  classical
  let G (t : T) := univ.filter (good t)
  let M (t : T) := ∑ x ∈ G t, p t x
  have part (t : T) : M t + (∑ x ∈ univ.filter (fun x => ¬good t x), p t x) = 1 := by
    rw [← pt t]
    exact Finset.sum_filter_add_sum_filter_not univ (good t) (p t)
  have unit (t : T) : M t ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨sum_nonneg (fun x _ => p0 t x), ?_⟩
    have h := Finset.sum_nonneg (s := univ.filter (fun x => ¬ good t x)) (fun x _ => p0 t x)
    linarith [part t]
  have allWeight : (∑ w : ∀ t, X t, ∏ t, p t (w t)) = 1 := by
    rw [← Fintype.prod_sum]
    simp [pt]
  have goodSet : univ.filter (fun w : ∀ t, X t => ∀ t, good t (w t)) = Fintype.piFinset G := by
    ext w
    simp [G]
  have goodMass : (∑ w ∈ univ.filter (fun w : ∀ t, X t => ∀ t, good t (w t)), ∏ t, p t (w t))
      = ∏ t, M t := by
    rw [goodSet, ← Finset.prod_univ_sum]
  have allPart := Finset.sum_filter_add_sum_filter_not (univ : Finset (∀ t, X t))
    (fun w => ∀ t, good t (w t)) (fun w => ∏ t, p t (w t))
  rw [allWeight, goodMass] at allPart
  calc
    _ = 1 - ∏ t, M t := by linarith
    _ ≤ ∑ t, (1 - M t) := product_deficit M unit univ
    _ ≤ ∑ _t : T, ξ := sum_le_sum (fun t _ => by linarith [part t, localBound t])
    _ = _ := by simp

#print axioms union_bound

/-- The second draw may use an entirely different mass function for each
outcome of the first draw. No independence between successive decisions is
assumed. -/
theorem conditional_pair {X Y : Type*} [Fintype X] [Fintype Y] (p : X → ℝ)
    (p0 : ∀ x, 0 ≤ p x) (pt : ∑ x, p x = 1)
    (q : X → Y → ℝ) (qt : ∀ x, ∑ y, q x y = 1)
    (first : X → Prop) (next : X → Y → Prop) {a b : ℝ} (hb : 0 ≤ b)
    (localOne : ∑ x ∈ univ.filter (fun x => ¬ first x), p x ≤ a)
    (localTwo : ∀ x, ∑ y ∈ univ.filter (fun y => ¬ next x y), q x y ≤ b) :
    ∑ w ∈ univ.filter (fun w : X × Y => ¬(first w.1 ∧ next w.1 w.2)),
      p w.1 * q w.1 w.2 ≤ a+b := by
  classical
  have each (x : X) : ∑ y, (if ¬(first x ∧ next x y) then p x * q x y else 0) ≤
      (if ¬first x then p x else 0) + p x*b := by
    by_cases h : first x
    · simp only [h, true_and, not_true_eq_false, if_false, zero_add]
      simpa only [sum_filter, mul_sum, mul_ite, mul_zero] using
        mul_le_mul_of_nonneg_left (localTwo x) (p0 x)
    · simp [h, ← mul_sum, qt, mul_nonneg (p0 x) hb]
  rw [sum_filter, Fintype.sum_prod_type]
  calc
    _ ≤ ∑ x, ((if ¬first x then p x else 0) + p x*b) := sum_le_sum (fun x _ => each x)
    _ = (∑ x ∈ univ.filter (fun x => ¬first x), p x) + b := by
      rw [sum_add_distrib, ← sum_mul, pt, one_mul, sum_filter]
    _ ≤ _ := add_le_add localOne le_rfl

#print axioms conditional_pair
end Paper01.ProductBad
