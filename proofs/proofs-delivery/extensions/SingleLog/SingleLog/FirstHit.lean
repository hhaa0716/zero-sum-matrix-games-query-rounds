import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! First-violation argument for one action and one omitted stage.
The trigger may include violations from any of the other specialists.
It is checked through the penultimate stage only. -/
namespace Paper01.SingleLog.FirstHit
open Finset
open scoped BigOperators

def score (g : ℕ → ℝ) (k : ℕ) := ∑ i ∈ range k, g i

theorem cumulative_bound (T : ℕ) (hT : 0 < T) (initial : Prop)
    [Decidable initial] (hit : ℕ → Prop) [DecidablePred hit] (g : ℕ → ℝ)
    (R jump : ℝ) (hR : 0 ≤ R) (hjump : 0 ≤ jump)
    (hgain : ∀ i < T, g i ≤ jump)
    (hquiet : ∀ i, i+1 < T → ¬hit i → score g (i+1) ≤ R)
    (hawake : (∑ i ∈ range T, if initial ∨ ∃ b < i, hit b then g i else 0) ≤ R) :
    score g T ≤ jump + 2*R := by
  classical
  by_cases hinit : initial
  · simp [hinit] at hawake
    unfold score
    linarith
  · let wake (i : ℕ) : Prop := initial ∨ ∃ b < i, hit b
    let cut (i : ℕ) : Prop := hit i ∨ i+1 = T
    have hex : ∃ i, cut i := ⟨T-1, Or.inr (by omega)⟩
    let b := Nat.find hex
    have hb : cut b := Nat.find_spec hex
    have hlast : b ≤ T-1 :=
      Nat.find_min' hex (show cut (T-1) from Or.inr (by omega))
    have hbT : b < T := by omega
    have hbefore (i : ℕ) (hi : i < b) : ¬ hit i :=
      fun h => (Nat.find_min hex hi) (Or.inl h)
    have hprefix : score g b ≤ R := by
      cases he : b with
      | zero => simpa [score] using hR
      | succ k =>
        have hq : ¬hit k := hbefore k (by omega)
        simpa using hquiet k (by omega) hq
    have hsplit : ∀ k ≤ T, b < k →
        score g k = score g b + g b +
          (∑ i ∈ range k, if wake i then g i else 0) := by
      intro k
      induction k with
      | zero => omega
      | succ k ih =>
        intro hk hbk
        by_cases heq : k = b
        · subst k
          have hn (i : ℕ) (hi : i ∈ range (b+1)) : ¬wake i := by
            intro h
            rcases h with h | ⟨j,hj,h⟩
            · exact hinit h
            · exact hbefore j (by have := mem_range.mp hi; omega) h
          rw [sum_eq_zero (fun i hi => if_neg (hn i hi)), add_zero]
          simp [score, sum_range_succ]
        · have hbk' : b < k := by omega
          have hreal : hit b := hb.resolve_right (by omega)
          have hwake : wake k := Or.inr ⟨b,hbk',hreal⟩
          calc
            score g (k+1) = score g k + g k := by simp [score, sum_range_succ]
            _ = _ := by rw [ih (by omega) hbk', sum_range_succ, if_pos hwake]; ring
    have h := hsplit T le_rfl hbT
    change (∑ i ∈ range T, if wake i then g i else 0) ≤ R at hawake
    linarith [hgain b hbT]

#print axioms cumulative_bound
end Paper01.SingleLog.FirstHit
