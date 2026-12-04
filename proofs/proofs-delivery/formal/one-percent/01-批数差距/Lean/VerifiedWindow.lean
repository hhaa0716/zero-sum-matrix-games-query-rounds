import FloorUpper
import GuardForced

/-! The two independently verified bounds in the same original model.
Each task has its own least dimension-independent near-linear batch cap. -/
namespace BinaryReduction.VerifiedWindow

open Paper01 Paper01.NearModel MeasureTheory CrossOptimal

private theorem necessary {s ε : ℝ} (hs : 0 < s) (hs4 : s < 1/4) {t : Task}
    (task : (t = .gap ∧ ε = s) ∨ (t = .value ∧ ε = s/2)) {R : ℕ}
    (h : Admissible t ε R) : 2*⌈1/s⌉₊ - 1 ≤ R := by
  obtain ⟨Ω, spaces, μ, hp, q, hq, runs⟩ := h
  let := spaces
  let := hp
  have strong : NearRates.Strong μ s (fun _ => R) q := by
    rcases task with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl runs
    · exact Or.inr runs
  obtain ⟨N, cap⟩ := GuardForced.strong_batches μ hs hs4 hq strong
  exact cap N le_rfl

theorem window (s : ℝ) (hs : 0<s) (hs4 : s<1/4) :
    (∃ r : ℕ, IsLeast {a | Admissible .value (s/2) a} r ∧
      2*⌈1/s⌉₊ - 1 ≤ r ∧ r ≤ 2*⌊1/s⌋₊ + 3) ∧
    (∃ r : ℕ, IsLeast {a | Admissible .gap s a} r ∧
      2*⌈1/s⌉₊ - 1 ≤ r ∧ r ≤ 2*⌊1/s⌋₊ + 3) := by
  obtain ⟨⟨rv, lv, _, hv⟩, ⟨rg, lg, _, hg⟩⟩ := FloorUpper.window s hs hs4
  exact ⟨⟨rv, lv, necessary hs hs4 (Or.inr ⟨rfl,rfl⟩) lv.1, hv⟩,
    ⟨rg, lg, necessary hs hs4 (Or.inl ⟨rfl,rfl⟩) lg.1, hg⟩⟩

theorem one_percent :
    (∃ r : ℕ, IsLeast {a | Admissible .value (1/200) a} r ∧ 199 ≤ r ∧ r ≤ 203) ∧
    (∃ r : ℕ, IsLeast {a | Admissible .gap (1/100) a} r ∧ 199 ≤ r ∧ r ≤ 203) := by
  convert window (1/100) (by norm_num) (by norm_num) using 1 <;> norm_num

#print axioms window
#print axioms one_percent
end BinaryReduction.VerifiedWindow
