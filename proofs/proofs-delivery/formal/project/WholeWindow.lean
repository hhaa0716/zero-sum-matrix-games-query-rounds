import WholeModel
import WholeJointLower

/-! Least feasible query-batch counts, for both input classes and all three
tasks. The joint lower bound requires measurability only of its own success
event, exactly as for either task in isolation. -/
namespace BinaryReduction.WholeWindow

open Paper01 MeasureTheory
noncomputable section

theorem binary_value_admissible (s : ℝ) (R : ℕ) :
    Admissible .binary .value s R ↔ CrossOptimal.Admissible .value (s/2) R := Iff.rfl

theorem binary_gap_admissible (s : ℝ) (R : ℕ) :
    Admissible .binary .gap s R ↔ CrossOptimal.Admissible .gap s R := Iff.rfl

private theorem marginal_lower {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {s : ℝ} (hs : 0<s) (hs4 : s<1/4) {R : ℕ} {q : ℕ → ℝ}
    (hq : NearModel.NearLinear q) (h : NearRates.Strong μ s (fun _ => R) q) :
    2*⌈1/s⌉₊-2 ≤ R := by
  obtain ⟨N, hN⟩ := (NearMain.nearlinear_batches μ hs hs4 hq).1 h
  exact hN N le_rfl

theorem lower (D : InputClass) (t : Task) (s : ℝ) (hs : 0<s) (hs4 : s<1/4)
    (R : ℕ) (h : Admissible D t s R) : 2*⌈1/s⌉₊-2 ≤ R := by
  obtain ⟨Ω, spaces, μ, hp, q, hq, hrun⟩ := h
  let := spaces
  let := hp
  have H := restrict_binary hrun
  cases t with
  | value => exact marginal_lower μ hs hs4 hq (Or.inr H)
  | gap => exact marginal_lower μ hs hs4 hq (Or.inl H)
  | both => exact WholeJointLower.lower μ s hs hs4 R q hq H

/-- The infimum is attained at all precisions used below. -/
def optimal (D : InputClass) (t : Task) (s : ℝ) : ℕ :=
  sInf {R | Admissible D t s R}

theorem optimal_isLeast (D : InputClass) (t : Task) (s : ℝ)
    (hs : 0<s) (hs1 : s≤1) :
    IsLeast {R | Admissible D t s R} (optimal D t s) := by
  exact ⟨Nat.sInf_mem ⟨_, upper D t s hs hs1⟩, fun _ h => Nat.sInf_le h⟩

/-- This single statement ranges over six separate least feasible caps;
it does not assert that any two of them coincide. -/
theorem five_batch_window (D : InputClass) (t : Task) (s : ℝ)
    (hs : 0<s) (hs4 : s<1/4) :
    2*⌈1/s⌉₊-2 ≤ optimal D t s ∧ optimal D t s ≤ 2*⌈1/s⌉₊+3 := by
  have hs1 : s ≤ 1 := by linarith
  have least := optimal_isLeast D t s hs hs1
  exact ⟨lower D t s hs hs4 _ least.1, least.2 (upper D t s hs hs1)⟩

theorem one_percent (D : InputClass) (t : Task) :
    198 ≤ optimal D t (1/100) ∧ optimal D t (1/100) ≤ 203 := by
  convert five_batch_window D t (1/100) (by norm_num) (by norm_num) using 1 <;> norm_num

#print axioms optimal_isLeast
#print axioms five_batch_window
#print axioms one_percent
end
end BinaryReduction.WholeWindow
