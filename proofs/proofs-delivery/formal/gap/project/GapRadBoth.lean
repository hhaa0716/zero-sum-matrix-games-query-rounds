import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! The row and column pools are independent given the past. A layer's
failure predicate is still allowed to depend on both pools. Conditional
one-pool estimates imply a joint probability bound by finite summation. -/
namespace Paper01.GapRad
open Finset
open scoped Classical

variable {R C H : Type*} [Fintype R] [Fintype C] [Fintype H]

theorem conditional_layer_union
    (p : R → ℝ) (q : C → ℝ) (hp : ∀ r, 0 ≤ p r) (hq : ∀ c, 0 ≤ q c)
    (h1p : ∑ r, p r = 1) (h1q : ∑ c, q c = 1)
    (badR badC : H → R → C → Prop) (eR eC : H → ℝ)
    (row : ∀ h c, (∑ r ∈ univ.filter (fun r => badR h r c), p r) ≤ eR h)
    (col : ∀ h r, (∑ c ∈ univ.filter (fun c => badC h r c), q c) ≤ eC h) :
    (∑ x ∈ univ.filter (fun x : R × C => ∃ h, badR h x.1 x.2 ∨ badC h x.1 x.2),
      p x.1 * q x.2) ≤ ∑ h, (eR h + eC h) := by
  classical
  let br (h : H) (x : R × C) : ℝ := if badR h x.1 x.2 then p x.1 * q x.2 else 0
  let bc (h : H) (x : R × C) : ℝ := if badC h x.1 x.2 then p x.1 * q x.2 else 0
  have hbR (h : H) (x : R × C) : 0 ≤ br h x := by
    dsimp [br]
    split
    · exact mul_nonneg (hp _) (hq _)
    · exact le_rfl
  have hbC (h : H) (x : R × C) : 0 ≤ bc h x := by
    dsimp [bc]
    split
    · exact mul_nonneg (hp _) (hq _)
    · exact le_rfl
  have pts (x : R × C) :
      (if ∃ h, badR h x.1 x.2 ∨ badC h x.1 x.2 then p x.1 * q x.2 else 0) ≤
      ∑ h, (br h x + bc h x) := by
    have pos (i : H) (_ : i ∈ univ) : 0 ≤ br i x + bc i x := add_nonneg (hbR _ _) (hbC _ _)
    split_ifs with h
    · obtain ⟨a, ha | ha⟩ := h
      · apply le_trans _ (single_le_sum pos (mem_univ a))
        simp only [br, if_pos ha]
        linarith only [hbC a x]
      · apply le_trans _ (single_le_sum pos (mem_univ a))
        simp only [bc, if_pos ha]
        linarith only [hbR a x]
    · exact sum_nonneg pos
  have hr (h : H) : (∑ x, br h x) ≤ eR h := by
    simp only [Fintype.sum_prod_type, br]
    rw [sum_comm]
    calc
      _ = ∑ c, (∑ r ∈ univ.filter (fun r => badR h r c), p r) * q c := by
        apply sum_congr rfl
        intro c _
        rw [sum_filter, sum_mul]
        exact sum_congr rfl fun r _ => by split_ifs <;> simp
      _ ≤ ∑ c, eR h * q c := sum_le_sum fun c _ => mul_le_mul_of_nonneg_right (row h c) (hq c)
      _ = _ := by rw [←mul_sum, h1q, mul_one]
  have hc (h : H) : (∑ x, bc h x) ≤ eC h := by
    simp only [Fintype.sum_prod_type, bc]
    calc
      _ = ∑ r, p r * (∑ c ∈ univ.filter (fun c => badC h r c), q c) := by
        apply sum_congr rfl
        intro r _
        rw [sum_filter, mul_sum]
        exact sum_congr rfl fun c _ => by split_ifs <;> simp
      _ ≤ ∑ r, p r * eC h := sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (col h r) (hp r)
      _ = _ := by rw [←sum_mul, h1p, one_mul]
  rw [sum_filter]
  calc
    _ ≤ ∑ x, ∑ h, (br h x + bc h x) := sum_le_sum fun x _ => pts x
    _ = ∑ h, ((∑ x, br h x) + ∑ x, bc h x) := by rw [sum_comm]; simp only [sum_add_distrib]
    _ ≤ _ := sum_le_sum fun h _ => add_le_add (hr h) (hc h)

#print axioms conditional_layer_union
end Paper01.GapRad
