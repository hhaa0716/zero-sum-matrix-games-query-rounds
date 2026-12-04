import CrossPlanCost
import CrossParameters

/-! On the two hitting events the untruncated plan fits its hard budget.
This holds for every dimension, with the finite table itself paying the
explicit allowance whenever it is small enough. -/
namespace BinaryReduction.CrossGoodCost

open Finset CrossParameters

theorem good_cost {n : ℕ} [NeZero n] {s : ℝ} (hs : 0 < s)
    (r c : Fin (m n s) → Fin n) (A : CrossPlan.Oracle n)
    (hr : r ∉ CrossHit.bad (CrossRun.rowScore (CrossPlan.pay A) (k := k n s))
      (b n s) (m n s))
    (hc : c ∉ CrossHit.bad (CrossRun.colScore (CrossPlan.pay A) (k := k n s))
      (b n s) (m n s)) :
    ((range (rounds s)).biUnion (CrossPlan.cells (delta_pos hs) r c A)).card ≤ Q n s := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  let _ : NeZero (m n s) := ⟨(m_pos hn s).ne'⟩
  let _ : NeZero (T s) := ⟨(T_pos s).ne'⟩
  have ok := CrossRun.good_seed_run (T := T s) (cap := b n s)
    (CrossPlan.pay A) (CrossPlan.pay_range A) (delta_pos hs) r c hr hc
  have footprint := CrossPlan.footprint_le (delta_pos hs) r c A (N s) (b n s)
    (fun t ht => ok.2.1 t (Nat.lt_succ_of_lt ht))
  by_cases small : T s * L n s < n
  · exact footprint.trans (small_cost hn s small)
  · exact (footprint.trans (min_le_left _ _)).trans (full_cost s (Nat.le_of_not_gt small))

#print axioms good_cost
end BinaryReduction.CrossGoodCost
