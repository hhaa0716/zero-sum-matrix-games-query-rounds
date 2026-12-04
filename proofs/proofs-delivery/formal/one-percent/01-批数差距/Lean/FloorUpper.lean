import TunedOriginal

/-! One cap valid on both sides of every reciprocal accuracy threshold. -/
namespace BinaryReduction.FloorUpper

theorem strict_slack (s : ℝ) (hs : 0 < s) : 1 / ((⌊1/s⌋₊ + 1 : ℕ) : ℝ) < s := by
  have hk : 0 < ((⌊1/s⌋₊ + 1 : ℕ) : ℝ) := by positivity
  have h : 1/s < ((⌊1/s⌋₊ + 1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (1/s)
  apply (div_lt_iff₀ hk).2
  simpa only [mul_comm] using (div_lt_iff₀ hs).1 h

/-- For every fixed positive s, both section-10 tasks admit this batch cap
with a near-linear query budget, including when 1/s is an integer. -/
theorem admissible (s : ℝ) (hs : 0 < s) :
    CrossOptimal.Admissible .value (s/2) (2*⌊1/s⌋₊+3) ∧
      CrossOptimal.Admissible .gap s (2*⌊1/s⌋₊+3) := by
  have h := TunedOriginal.admissible (⌊1/s⌋₊+1) (Nat.succ_pos _) s (strict_slack s hs)
  simpa only [show 2*(⌊1/s⌋₊+1)+1 = 2*⌊1/s⌋₊+3 by omega] using h

/-- Compare to the originally proved ceiling lower bound for either minimum. -/
theorem window (s : ℝ) (hs : 0<s) (hs4 : s<1/4) :
    (∃ r : ℕ, IsLeast {a | CrossOptimal.Admissible .value (s/2) a} r ∧
      2*⌈1/s⌉₊-2 ≤ r ∧ r ≤ 2*⌊1/s⌋₊+3) ∧
    (∃ r : ℕ, IsLeast {a | CrossOptimal.Admissible .gap s a} r ∧
      2*⌈1/s⌉₊-2 ≤ r ∧ r ≤ 2*⌊1/s⌋₊+3) := by
  obtain ⟨av, ag⟩ := admissible s hs
  obtain ⟨⟨rv, lv, hv, _⟩, ⟨rg, lg, hg, _⟩⟩ := CrossOptimal.five_batch_window s hs hs4
  exact ⟨⟨rv, lv, hv, lv.2 av⟩, ⟨rg, lg, hg, lg.2 ag⟩⟩

#print axioms admissible
#print axioms window
end BinaryReduction.FloorUpper
