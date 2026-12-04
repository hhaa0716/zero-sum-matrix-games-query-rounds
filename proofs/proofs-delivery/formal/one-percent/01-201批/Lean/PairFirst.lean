import NoiseExploreBase

/-! On a fixed simulated trajectory a noisy terminal entry that is queried
several times before the last batch is charged on its first occurrence. -/
namespace Paper01.NoiseExposure
open Adaptive Finset
variable {C A : Type*} [DecidableEq C] {d : ℕ}

theorem earlier_fresh (ask : Rule C A) (reply : ℕ → C → Fin d → A)
    (z : C → Fin d) {q : C} {t : ℕ}
    (hq : q ∈ ask t (run ask (fun j p => reply j p (z p)) t)) :
    ∃ j ≤ t, q ∈ fresh ask reply z j := by
  classical
  let P (j : ℕ) := q ∈ ask j (run ask (fun u p => reply u p (z p)) j)
  have existsTime : ∃ j, P j := ⟨t, hq⟩
  let j := Nat.find existsTime
  have occurs : P j := Nat.find_spec existsTime
  refine ⟨j, Nat.find_min' existsTime hq, mem_sdiff.mpr ⟨List.mem_toFinset.mpr occurs, ?_⟩⟩
  intro seenBefore
  obtain ⟨i, hi, previous⟩ := (mem_seen ..).mp seenBefore
  exact (Nat.find_min existsTime hi) previous

theorem exists_fresh_of_queried (ask : Rule C A) (reply : ℕ → C → Fin d → A)
    (z : C → Fin d) (P : C → Prop) (T : ℕ) :
    (∃ j < T, ∃ q ∈ ask j (run ask (fun u p => reply u p (z p)) j), P q) ↔
      ∃ j < T, ∃ q ∈ fresh ask reply z j, P q := by
  constructor
  · rintro ⟨j, hj, q, hq, hP⟩
    obtain ⟨i, hi, freshHit⟩ := earlier_fresh ask reply z hq
    exact ⟨i, lt_of_le_of_lt hi hj, q, freshHit, hP⟩
  · rintro ⟨j, hj, q, hq, hP⟩
    exact ⟨j, hj, q, List.mem_toFinset.mp (mem_sdiff.mp hq).1, hP⟩

#print axioms earlier_fresh
#print axioms exists_fresh_of_queried
end Paper01.NoiseExposure
