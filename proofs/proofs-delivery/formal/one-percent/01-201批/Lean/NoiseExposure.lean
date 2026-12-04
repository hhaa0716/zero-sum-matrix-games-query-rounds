import NoiseExploreBase
import NoiseFiber
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Integrating over the independent noise table. Distinct positive
addresses seen by an adaptive bounded rule cost exactly a factor 1/d in
expectation, proved by summing the equal-size fibers of first exposure. -/
namespace Paper01.NoiseExposure
open Paper01.Adaptive Finset
variable {C A : Type*} [Fintype C] [DecidableEq C] {d : ℕ}

theorem sum_marked_eq (ask : Rule C A) (reply : ℕ → C → Fin d → A)
    (T : ℕ) (a0 : Fin d) :
    d * (∑ z : C → Fin d, ((seen ask reply z T).filter (fun q => z q = a0)).card) =
      ∑ z : C → Fin d, (seen ask reply z T).card := by
  classical
  let P (q : C) (z : C → Fin d) := q ∈ seen ask reply z T
  have fiber (q : C) :
      d * (∑ z : C → Fin d, if P q z ∧ z q = a0 then 1 else 0) =
        ∑ z : C → Fin d, if P q z then 1 else 0 := by
    have h := NoiseFiber.coord_count q a0 (P q) (seen_iff_of_agree_off ask reply T q)
    rw [card_eq_sum_ite (subset_univ (univ.filter (fun z => P q z ∧ z q = a0))),
        card_eq_sum_ite (subset_univ (univ.filter (P q)))] at h
    simpa only [mem_filter, mem_univ, true_and] using h
  have marked (z : C → Fin d) : ((seen ask reply z T).filter (fun q => z q = a0)).card =
      ∑ q : C, if P q z ∧ z q = a0 then 1 else 0 := by
    rw [card_eq_sum_ite (subset_univ _)]
    simp only [mem_filter, P]
  calc
    _ = d * (∑ z : C → Fin d, ∑ q : C, if P q z ∧ z q = a0 then 1 else 0) := by
      simp_rw [marked]
    _ = ∑ q : C, d * (∑ z : C → Fin d, if P q z ∧ z q = a0 then 1 else 0) := by
      rw [sum_comm, mul_sum]
    _ = ∑ q : C, ∑ z : C → Fin d, if P q z then 1 else 0 := sum_congr rfl fun q _ => fiber q
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun z _ => (card_eq_sum_ite (subset_univ (seen ask reply z T))).symm

theorem sum_marked_le (ask : Rule C A) (reply : ℕ → C → Fin d → A)
    (T B : ℕ) (a0 : Fin d)
    (budget : ∀ z : C → Fin d, queryCount (run ask (fun j p => reply j p (z p)) T) ≤ B) :
    d * (∑ z : C → Fin d, ((seen ask reply z T).filter (fun q => z q = a0)).card) ≤
      Fintype.card (C → Fin d) * B := by
  rw [sum_marked_eq]
  simpa using (sum_le_sum (s := univ) (fun z _ => (seen_le_queryCount ask reply z T).trans (budget z)))

theorem sum_fresh_marked_le (ask : Rule C A) (reply : ℕ → C → Fin d → A)
    (T B : ℕ) (a0 : Fin d)
    (budget : ∀ z : C → Fin d, queryCount (run ask (fun j p => reply j p (z p)) T) ≤ B) :
    d * (∑ z : C → Fin d, ∑ t : Fin T, ((fresh ask reply z t).filter (fun q => z q = a0)).card) ≤
      Fintype.card (C → Fin d) * B := by
  have h (z : C → Fin d) := (Fin.sum_univ_eq_sum_range
    (fun t => ((fresh ask reply z t).filter (fun q => z q=a0)).card) T).trans
    (fresh_marked_sum ask reply z T a0)
  simp_rw [h]
  exact sum_marked_le ask reply T B a0 budget

#print axioms sum_marked_eq
#print axioms sum_fresh_marked_le
end Paper01.NoiseExposure
