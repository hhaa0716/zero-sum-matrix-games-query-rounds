import GapRadProduct
import GapRadGhost
import Mathlib.Data.List.OfFn

/-! The recursively sampled list and the explicitly weighted product tuple
give the same expectation for every statistic of the ordered observations. -/

namespace Paper01.GapRadProduct

variable {α : Type*} [Fintype α]

theorem iid_eq_mean (w : α → ℝ) (k : ℕ) (h : List α → ℝ) :
    GapRadGhost.iid w k h = mean w (fun a : Fin k → α => h (List.ofFn a)) := by
  induction k generalizing h with
  | zero => simp only [GapRadGhost.iid, mean_zero_dim, List.ofFn_zero]
  | succ k ih =>
    rw [mean_cons]
    simp only [GapRadGhost.iid, GapRadGhost.expect, ih, List.ofFn_cons]

end Paper01.GapRadProduct
