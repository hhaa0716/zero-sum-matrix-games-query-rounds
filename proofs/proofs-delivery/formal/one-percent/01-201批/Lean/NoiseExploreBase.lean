import AdaptiveTranscript
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators

/-! Distinct addresses encountered by an adaptive batched rule. Each
reply sees the noise value at its own address and no other noise coordinate. -/
namespace Paper01.NoiseExposure
open Paper01.Adaptive Finset

variable {C A : Type*} [DecidableEq C] {d : ℕ}

def seen (ask : Rule C A) (reply : ℕ → C → Fin d → A) (z : C → Fin d) : ℕ → Finset C
  | 0 => ∅
  | t+1 => seen ask reply z t ∪ (ask t (run ask (fun j q => reply j q (z q)) t)).toFinset

def fresh (ask : Rule C A) (reply : ℕ → C → Fin d → A) (z : C → Fin d) (t : ℕ) : Finset C :=
  (ask t (run ask (fun j q => reply j q (z q)) t)).toFinset \ seen ask reply z t

theorem mem_seen (ask : Rule C A) (reply : ℕ → C → Fin d → A) (z : C → Fin d) (T : ℕ) (q : C) :
    q ∈ seen ask reply z T ↔ ∃ t < T, q ∈ ask t (run ask (fun j p => reply j p (z p)) t) := by
  induction T with
  | zero => simp [seen]
  | succ T ih =>
    simp only [seen, mem_union, ih, List.mem_toFinset]
    constructor
    · rintro (⟨t,h,ha⟩ | ha)
      · exact ⟨t, by omega, ha⟩
      · exact ⟨T, by omega, ha⟩
    · rintro ⟨t,ht,ha⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ ht) with h | rfl
      · exact Or.inl ⟨t,h,ha⟩
      · exact Or.inr ha

private theorem unseen_transfer (ask : Rule C A) (reply : ℕ → C → Fin d → A)
    {x y : C → Fin d} (q : C) (eqOff : ∀ p, p ≠ q → x p = y p) (T : ℕ)
    (hq : q ∉ seen ask reply x T) : q ∉ seen ask reply y T := by
  intro hy
  obtain ⟨t, ht, hit⟩ := (mem_seen ..).mp hy
  have same : run ask (fun j p => reply j p (x p)) t = run ask (fun j p => reply j p (y p)) t := by
    apply run_eq_on_simulated_queries
    intro u hu p hp
    rw [eqOff p (by
      rintro rfl
      exact hq ((mem_seen ..).mpr ⟨u, by omega, hp⟩))]
  exact hq ((mem_seen ..).mpr ⟨t, ht, same ▸ hit⟩)

/-- Whether an address is ever requested is independent of its own value. -/
theorem seen_iff_of_agree_off (ask : Rule C A) (reply : ℕ → C → Fin d → A) (T : ℕ)
    (q : C) (x y : C → Fin d) (eqOff : ∀ p, p ≠ q → x p = y p) :
    q ∈ seen ask reply x T ↔ q ∈ seen ask reply y T := by
  classical
  exact not_iff_not.mp ⟨unseen_transfer ask reply q eqOff T,
    unseen_transfer ask reply q (fun p hp => (eqOff p hp).symm) T⟩

theorem seen_le_queryCount (ask : Rule C A) (reply : ℕ → C → Fin d → A) (z : C → Fin d) (T : ℕ) :
    (seen ask reply z T).card ≤ queryCount (run ask (fun j p => reply j p (z p)) T) := by
  induction T with
  | zero => simp [seen,run,queryCount]
  | succ T ih =>
    rw [seen, queryCount_succ, Nat.add_comm]
    exact (card_union_le ..).trans (Nat.add_le_add ih (List.toFinset_card_le _))

theorem fresh_marked_sum (ask : Rule C A) (reply : ℕ → C → Fin d → A)
    (z : C → Fin d) (T : ℕ) (a0 : Fin d) :
    ∑ t ∈ range T, ((fresh ask reply z t).filter (fun q => z q = a0)).card =
      ((seen ask reply z T).filter (fun q => z q = a0)).card := by
  induction T with
  | zero => simp [seen]
  | succ T ih =>
    rw [sum_range_succ, ih]
    let U := seen ask reply z T
    let V := (ask T (run ask (fun j p => reply j p (z p)) T)).toFinset
    let P := fun q => z q = a0
    change (U.filter P).card + ((V \ U).filter P).card = ((U ∪ V).filter P).card
    have eq : (U ∪ V).filter P = U.filter P ∪ (V \ U).filter P := by ext a; simp; tauto
    rw [eq, card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro q hU hV
    exact (mem_sdiff.mp (mem_filter.mp hV).1).2 (mem_filter.mp hU).1

end Paper01.NoiseExposure
