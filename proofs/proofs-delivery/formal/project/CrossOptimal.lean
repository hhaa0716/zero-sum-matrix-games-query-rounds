import CrossOriginalModel
import CrossNearLinear
import NearMain

/-! In paper 01's original randomized model, the least dimension-independent
batch cap for a near-linear expected query budget is bracketed separately for
estimating the value and finding strategies. Each dimension may have its own
private random tape, as in the lower bound. -/
namespace BinaryReduction.CrossOptimal

open Paper01 Paper01.NearModel MeasureTheory
open CrossParameters
noncomputable section

/-- A fixed batch cap for one task, on every positive dimension. The budget
and the private laws may be chosen by the algorithm. -/
def Admissible (t : Task) (ε : ℝ) (R : ℕ) : Prop :=
  ∃ (Ω : ℕ → Type) (spaces : ∀ n, MeasurableSpace (Ω n)),
    letI := spaces
    ∃ (μ : (n : ℕ) → Measure (Ω n)), (∀ n, IsProbabilityMeasure (μ n)) ∧
      ∃ q : ℕ → ℝ, NearLinear q ∧ Family μ t ε (fun _ => R) q

/-- The dimension-zero tape is irrelevant to Family. Giving it the
dimension-one law makes the tape family a probability space at every index. -/
private abbrev tape (s : ℝ) (n : ℕ) :=
  CrossCoins.Coins (n.pred+1) (m (n.pred+1) s)

private def tapes (s : ℝ) (n : ℕ) : Measure (tape s n) :=
  CrossCoins.law (n.pred+1) (m (n.pred+1) s)

private theorem upper (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1)
    (t : Task) (ε : ℝ)
    (runs : ∀ n : ℕ, [NeZero n] →
      HasAlgorithm (n:=n) (CrossCoins.law n (m n s)) t ε (rounds s) (Q n s)) :
    Admissible t ε (2*⌈1/s⌉₊+3) := by
  refine ⟨tape s, fun _ => inferInstance, tapes s, fun n => ?_,
    fun n => (Q n s : ℝ), nearlinear_budget s hs hs1, ?_⟩
  · unfold tapes
    infer_instance
  · intro n hn
    cases n with
    | zero => omega
    | succ d =>
      simpa only [tapes, Nat.pred_succ, rounds_eq] using runs (d+1)

private theorem lower {s ε : ℝ} (hs : 0<s) (hs4 : s<1/4) {t : Task}
    (task : (t = .gap ∧ ε = s) ∨ (t = .value ∧ ε = s/2)) {R : ℕ}
    (h : Admissible t ε R) : 2*⌈1/s⌉₊-2 ≤ R := by
  obtain ⟨Ω, spaces, μ, hp, q, hq, runs⟩ := h
  let := spaces
  let := hp
  have H : NearRates.Strong μ s (fun _ => R) q := by
    rcases task with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl runs
    · exact Or.inr runs
  obtain ⟨threshold, hR⟩ := (NearMain.nearlinear_batches μ hs hs4 hq).1 H
  exact hR threshold le_rfl

private theorem least_between {P : ℕ → Prop} {l u : ℕ}
    (hu : P u) (hl : ∀ r, P r → l ≤ r) :
    ∃ r : ℕ, IsLeast {a | P a} r ∧ l ≤ r ∧ r ≤ u := by
  classical
  have ex : ∃ r, P r := ⟨u,hu⟩
  exact ⟨Nat.find ex, ⟨Nat.find_spec ex, fun _ h => Nat.find_min' ex h⟩,
    hl _ (Nat.find_spec ex), Nat.find_min' ex hu⟩

/-- The optimal batch caps for each of these tasks lie in the same
five-batch interval; no equality of their individual optima is assumed. -/
theorem five_batch_window (s : ℝ) (hs : 0<s) (hs4 : s<1/4) :
    (∃ r : ℕ, IsLeast {a | Admissible .value (s/2) a} r ∧
      2*⌈1/s⌉₊-2 ≤ r ∧ r ≤ 2*⌈1/s⌉₊+3) ∧
    (∃ r : ℕ, IsLeast {a | Admissible .gap s a} r ∧
      2*⌈1/s⌉₊-2 ≤ r ∧ r ≤ 2*⌈1/s⌉₊+3) := by
  have hs1 : s ≤ 1 := by linarith
  constructor
  · apply least_between (upper s hs hs1 .value (s/2)
      (fun n _ => CrossOriginalModel.value_algorithm n s hs hs1))
    exact fun _ hr => lower hs hs4 (Or.inr ⟨rfl,rfl⟩) hr
  · apply least_between (upper s hs hs1 .gap s
      (fun n _ => CrossOriginalModel.gap_algorithm n s hs hs1))
    exact fun _ hr => lower hs hs4 (Or.inl ⟨rfl,rfl⟩) hr

theorem one_percent :
    (∃ r : ℕ, IsLeast {a | Admissible .value (1/200) a} r ∧ 198 ≤ r ∧ r ≤ 203) ∧
    (∃ r : ℕ, IsLeast {a | Admissible .gap (1/100) a} r ∧ 198 ≤ r ∧ r ≤ 203) := by
  convert five_batch_window (1/100) (by norm_num) (by norm_num) using 1 <;> norm_num

#print axioms five_batch_window
#print axioms one_percent
end
end BinaryReduction.CrossOptimal
