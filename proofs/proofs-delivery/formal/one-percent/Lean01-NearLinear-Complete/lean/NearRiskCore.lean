import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Counting transfer after coupling two bit values, or after forcing a
large output coordinate on an unobserved terminal column. All worlds are
counted equally. Independence is not required by either counting step. -/
namespace Paper01.NearRiskCore
open Finset
open scoped Classical
noncomputable section

variable {W : Type*} [Fintype W]

theorem bit_bound (bad : Finset W) (success : Bool → W → Prop) (risk : ℝ)
    (hit : (bad.card:ℝ) ≤ risk * Fintype.card W)
    (disjoint : ∀ w, w ∉ bad → success false w → ¬ success true w) :
    ((univ.filter (fun z : Bool × W => success z.1 z.2)).card:ℝ) ≤
      (1/2 + risk) * Fintype.card (Bool × W) := by
  classical
  let b (w : W) := if w ∈ bad then 1 else (0:ℕ)
  let count (i : Bool) (w : W) := if success i w then 1 else (0:ℕ)
  have pair (w : W) : count true w + count false w ≤ 1 + b w := by
    by_cases he : w ∈ bad
    · simp only [b, he, if_true, count]
      split_ifs <;> decide
    · by_cases hf : success false w
      · simp [b, he, count, hf, disjoint w he hf]
      · simp only [b,he,if_false,count,hf,add_zero]
        split_ifs <;> decide
  have counted : (univ.filter (fun z : Bool × W => success z.1 z.2)).card ≤
      Fintype.card W + bad.card := calc
    _ = ∑ z : Bool × W, count z.1 z.2 := by simp [count]
    _ = ∑ w, (count true w + count false w) := by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, sum_add_distrib]
    _ ≤ ∑ w, (1 + b w) := sum_le_sum fun w _ => pair w
    _ = _ := by simp [sum_add_distrib,b]
  have scaled : ((univ.filter (fun z : Bool × W => success z.1 z.2)).card:ℝ) ≤
      (Fintype.card W:ℝ) + bad.card := by exact_mod_cast counted
  rw [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
  linarith [Nat.cast_nonneg (α:=ℝ) bad.card]

theorem search_bound (bad heavy : Finset W) (success : W → Prop) (p h : ℝ)
    (hit : (bad.card:ℝ) ≤ p * Fintype.card W) (terminal : (heavy.card:ℝ) ≤ h * Fintype.card W)
    (outside : ∀ w, success w → w ∉ bad → w ∈ heavy) :
    ((univ.filter success).card:ℝ) ≤ (p+h)*Fintype.card W := by
  classical
  have inc : univ.filter success ⊆ bad ∪ heavy := by
    intro w hw
    by_cases hbad : w ∈ bad
    · exact mem_union_left _ hbad
    · exact mem_union_right _ (outside w (mem_filter.mp hw).2 hbad)
  have hc : (univ.filter success).card ≤ bad.card + heavy.card :=
    (card_le_card inc).trans (card_union_le _ _)
  have hr : ((univ.filter success).card:ℝ) ≤ (bad.card:ℝ) + heavy.card := by exact_mod_cast hc
  rw [add_mul]
  exact hr.trans (add_le_add hit terminal)

#print axioms bit_bound
#print axioms search_bound
end
end Paper01.NearRiskCore
