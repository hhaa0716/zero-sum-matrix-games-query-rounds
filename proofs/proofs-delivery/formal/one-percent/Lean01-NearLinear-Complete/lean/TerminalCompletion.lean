import SearchWitness
import UniformCompletion

/-! A fixed output strategy can place substantial mass on the unknown
terminal row on only a small fraction of completions of its revealed prefix. -/

namespace HiddenPath.Search

open Lean01.UniformCompletion
open Finset

/-- Count the fraction of completed physical labelings whose still-hidden
terminal row is a heavy coordinate of a *fixed* searched strategy.
When X is the prefix transcript, the same strategy is used throughout
this fiber. Multiplying out avoids division and includes all fiber sizes. -/
theorem heavy_terminal_fiber_count {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (S : Finset I) (T : Finset J) (br : Equiv.Perm I) (bc : Equiv.Perm J)
    (i : Remaining S) (x : Mixed I) {a : ℝ} (ha : 0 < a) :
    (((wholeFiber S T br bc).filter (fun w => a ≤ x.weight (w.1 i.val))).card : ℝ) *
      (a * (Fintype.card (Remaining S) : ℝ)) ≤ (wholeFiber S T br bc).card := by
  classical
  let W := wholeFiber S T br bc
  let heavy := univ.filter (fun j : I => a ≤ x.weight j)
  let N := Fintype.card (Remaining S)
  have counts : (W.filter (fun w => a ≤ x.weight (w.1 i.val))).card * N ≤ heavy.card * W.card := by
    calc
      _ = (W.filter (fun w => w.1 i.val ∈ heavy)).card * N := by simp [heavy]
      _ = ∑ j ∈ heavy, (W.filter (fun w => w.1 i.val = j)).card * N := by
        rw [← sum_card_fiberwise_eq_card_filter, Finset.sum_mul]
      _ ≤ ∑ _j ∈ heavy, W.card := by
        exact sum_le_sum (fun j _ => full_row_count S T br bc i j)
      _ = _ := by simp
  have card_heavy : (heavy.card : ℝ) * a ≤ 1 := by
    calc
      (heavy.card : ℝ) * a = ∑ _ ∈ heavy, a := by simp
      _ ≤ ∑ j ∈ heavy, x.weight j := by
        exact sum_le_sum (fun j hj => (mem_filter.mp hj).2)
      _ ≤ ∑ j, x.weight j := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun j _ _ => x.nonneg j)
      _ = 1 := x.total
  have cr : ((W.filter (fun w => a ≤ x.weight (w.1 i.val))).card : ℝ) * N ≤
      (heavy.card : ℝ) * W.card := by exact_mod_cast counts
  let count : ℝ := (W.filter (fun w => a ≤ x.weight (w.1 i.val))).card
  change count * (a * N) ≤ (W.card : ℝ)
  calc
    count * (a * N) = (count * N) * a := by ring
    _ ≤ (heavy.card * W.card : ℝ) * a := mul_le_mul_of_nonneg_right cr ha.le
    _ = (heavy.card * a : ℝ) * W.card := by ring
    _ ≤ 1 * (W.card : ℝ) := mul_le_mul_of_nonneg_right card_heavy (by positivity)
    _ = _ := one_mul _

end HiddenPath.Search
