import PairScale
import PairLabels
import PairShell

/-! All ordering and endpoint conditions for the concrete 99-layer
construction at dimension N^4950. -/
namespace Paper01.PairFiniteInput
open PairScale
set_option exponentiation.threshold 10000

structure Conditions (N : ℕ) : Prop where
  positive : 0 < n N
  distinct : 99 < n N
  colors : 4 ≤ d N
  rows : 0 < g N ∧ g N ≤ m N ∧ m N ≤ n N
  terminal : 0 < t N 99
  core : t N 0 < n N
  step : ∀ a < 99, t N (a+1) < t N a
  nested : ∀ a b, a ≤ b → b ≤ 99 → t N b ≤ t N a
  thickness : ∀ a < 99, topWidth N ≤ t N a

theorem parameters {N : ℕ} (h : 2 ≤ N) : Conditions N := by
  obtain ⟨_,hg,hm,hfit,hu,_,_,hn⟩ := PairScale.parameters h
  have hd : 4 ≤ d N := by
    calc
      4 ≤ N^2 := (show 4 ≤ 2^2 by decide).trans (Nat.pow_le_pow_left h 2)
      _ ≤ d N := pow_le_pow_right' (by omega : 1 ≤ N) (by decide : 2 ≤ 297)
  have core : t N 0 < n N := by
    change N^4948 < N^4950
    exact Nat.pow_lt_pow_right h (by decide)
  have decrease (a : ℕ) (ha : a<99) := (PairScale.bounds h a ha).2.2.2
  have nested (a b : ℕ) (hab : a≤b) (hb : b≤99) : t N b ≤ t N a := by
    induction b with
    | zero => have := Nat.eq_zero_of_le_zero hab; subst a; rfl
    | succ b ih =>
      by_cases he : a = b+1
      · subst a; rfl
      · exact (decrease b (by omega)).le.trans (ih (by omega) (by omega))
  exact ⟨by omega, by omega, hd, ⟨hg,hm,hfit⟩, hu, core, decrease, nested,
    fun a ha => (PairScale.bounds h a ha).1⟩

theorem shellNested {N : ℕ} (h : 2≤N) :
    PairShell.Nested 99 (t N 0) (t N) := by
  simpa only [PairShell.Nested, PairShell.sizes_self] using (parameters h).nested

end Paper01.PairFiniteInput
