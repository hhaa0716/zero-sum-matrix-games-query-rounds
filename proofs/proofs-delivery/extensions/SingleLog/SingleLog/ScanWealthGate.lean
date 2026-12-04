import SingleLog.CumulativeScan
import SingleLog.MeasureProtocol

/-! A raw scanner may discard histories whose stage-end wealth exceeds
the threshold. A stage end occurs inside the query-free computation on the
rectangle; detecting it never requires the next batch of support lines. -/
namespace Paper01.SingleLog.ScanWealthGate

open RectangleRun CumulativeScan MeasureTheory
variable {n T K m : ℕ} {W Y Ω : Type}

def terminalOverflow (L : Local n T K m W Y) (wealth : W → ℝ) (B : ℝ)
    (s : State n T W) (M : Table n) : Prop :=
  B < wealth (L.select s M).memory

theorem triggered_iff (L : Local n T K m W Y) (wealth : W → ℝ) (B : ℝ)
    (A : Table n) (t : ℕ) :
    L.algorithm.triggered (terminalOverflow L wealth B) A t ↔
      ∃ k ≤ t, B < wealth (L.algorithm.stage A (k+1)).memory := Iff.rfl

/-- All endpoints up to and including the last stage are bounded on exactly
the quiet histories, provided the initial wealth is admissible. -/
theorem quiet_prefix (L : Local n T K m W Y) (wealth : W → ℝ) (B : ℝ)
    (init : wealth L.initial ≤ B) (A : Table n) (t : ℕ) :
    (¬ L.algorithm.triggered (terminalOverflow L wealth B) A t) ↔
      ∀ k ≤ t+1, wealth (L.algorithm.stage A k).memory ≤ B := by
  rw [triggered_iff]
  constructor
  · intro quiet k hk
    cases k with
    | zero => exact init
    | succ k => exact le_of_not_gt fun h => quiet ⟨k,by omega,h⟩
  · intro bounded
    rintro ⟨k,hk,exceeds⟩
    exact (not_lt_of_ge (bounded (k+1) (by omega))) exceeds

/-- A test for overflow at any microscopic update includes the last
microscopic update. Its quiet event therefore bounds every stage prefix. -/
theorem quiet_prefix_of_test (L : Local n T K m W Y) (wealth : W → ℝ) (B : ℝ)
    (init : wealth L.initial ≤ B) (A : Table n) (t : ℕ)
    (test : CumulativeScan.State n T W → Table n → Prop)
    (covers : ∀ state M, terminalOverflow L wealth B state M → test state M)
    (quiet : ¬ L.algorithm.triggered test A t) :
    ∀ k ≤ t+1, wealth (L.algorithm.stage A k).memory ≤ B := by
  apply (quiet_prefix L wealth B init A t).mp
  rintro ⟨k,hk,exceeds⟩
  exact quiet ⟨k,hk,covers _ _ exceeds⟩

/-- Transfer a crossing estimate for the microscopic (K)-step process
to the actual stage-end query test. Only equality of wealth at stage ends
is needed, including the last one. -/
theorem crossing_le_microsteps [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Ω → Local n T K m W Y) (wealth : W → ℝ) (B : ℝ) (A : Table n) (t : ℕ)
    (micro : Ω → ℕ → ℝ)
    (endpoints : ∀ w k, k ≤ t →
      wealth ((F w).algorithm.stage A (k+1)).memory = micro w ((k+1)*K)) :
    μ.real {w | (F w).algorithm.triggered (terminalOverflow (F w) wealth B) A t} ≤
      μ.real {w | ∃ l ≤ (t+1)*K, B < micro w l} := by
  refine measureReal_mono ?_
  intro w hit
  obtain ⟨k,hk,exceeds⟩ := (triggered_iff (F w) wealth B A t).mp hit
  exact ⟨(k+1)*K,Nat.mul_le_mul_right K (by omega),endpoints w k hk ▸ exceeds⟩

#print axioms quiet_prefix
#print axioms crossing_le_microsteps
end Paper01.SingleLog.ScanWealthGate
