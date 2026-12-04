import Mathlib

/-! A cyclic zero-one block with a prescribed integer row and column sum. -/
namespace Paper01.FrontCirculant

open Finset

def raw {d : ℕ} [NeZero d] (t : ℕ) (u v : Fin d) : ℚ :=
  if (u + v).val < t then 1 else 0

theorem binary {d : ℕ} [NeZero d] (t : ℕ) (u v : Fin d) :
    raw t u v = 0 ∨ raw t u v = 1 := by
  unfold raw
  split <;> simp

private theorem sum_initial {d t : ℕ} (ht : t ≤ d) :
    (∑ j : Fin d, if j.val < t then (1 : ℚ) else 0) = t := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < t then (1 : ℚ) else 0)]
  have count : (range d).filter (· < t) = range t := by
    ext k
    simp only [mem_filter, mem_range]
    omega
  rw [← sum_filter, count]
  simp

theorem row_sum {d t : ℕ} [NeZero d] (ht : t ≤ d) (u : Fin d) :
    (∑ v, raw t u v) = (t : ℚ) := by
  exact (Equiv.sum_comp (Equiv.addLeft u) (fun z : Fin d => if z.val < t then (1 : ℚ) else 0)).trans
    (sum_initial ht)

theorem col_sum {d t : ℕ} [NeZero d] (ht : t ≤ d) (v : Fin d) :
    (∑ u, raw t u v) = (t : ℚ) := by
  simpa only [raw, add_comm] using row_sum ht v

end Paper01.FrontCirculant
