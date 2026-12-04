import TightValueMain

/-! The finite seed quotient preserves one success event for the combined task.
The same record supplies the value, both strategies and the pathwise bill. -/
namespace Paper01.CurveJoint
open MeasureTheory Adaptive PathCollision ValueQueryModel BinaryReduction.WholeWindow
open scoped Classical
noncomputable section

def Available (n : ℕ) [NeZero n] (s : ℝ) (R Q : ℕ) : Prop :=
  ∃ (Ω : Type) (m : MeasurableSpace Ω), letI := m
    ∃ μ : Measure Ω, IsProbabilityMeasure μ ∧
      DiagAlgorithm.HardAlgorithm (n:=n) μ .binary .both s R Q

theorem of_private_rule {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} [NeZero n] (s : ℝ) (R Q : ℕ)
    (ask : Ω → Rule (Cell n) ℚ) (out : Ω → Transcript (Cell n) ℚ → Output .both n)
    (win : TightMW.Board n → Ω → Prop)
    (hm : ∀ b, MeasurableSet {z | win b z})
    (hp : ∀ b, (2/3:ℝ) ≤ μ.real {z | win b z})
    (paid : ∀ A : MatrixInput n, Allowed .binary A → ∀ z, queryCount (observe ask R A z) ≤ Q)
    (correct : ∀ A : MatrixInput n, Allowed .binary A → ∀ z, win (TightActualBinary.bits A) z →
      Good A s .both (out z (observe ask R A z))) : Available n s R Q := by
  let : Fact (∀ b, MeasurableSet {z | win b z}) := ⟨hm⟩
  let ν := TightCompression.law μ win
  let rep := TightCompression.representative win
  let ask' (w : TightCompression.Seed win) := ask (rep w)
  let out' (w : TightCompression.Seed win) := out (rep w)
  refine ⟨TightCompression.Seed win, inferInstance, ν, inferInstance, ask', out', ?_⟩
  intro A hA
  have cost (w : TightCompression.Seed win) : queryCount (observe ask' R A w) ≤ Q :=
    paid A hA (rep w)
  refine ⟨cost, BinaryReduction.CrossOriginalModel.performance_of_pathwise
    ν ask' R A Q _ cost ?_⟩
  calc
    (2/3:ℝ) ≤ μ.real {z | win (TightActualBinary.bits A) z} := hp _
    _ = ν.real {w | win (TightActualBinary.bits A) (rep w)} :=
      (TightCompression.preserve μ win hm _).symm
    _ ≤ _ := measureReal_mono (fun w hw => correct A hA (rep w) hw)

def publicOutput {n : ℕ} [NeZero n] (st : TightState.S n) : Output .both n :=
  let p := TightImplemented.report st
  (p.1, Upper.OutputMatch.lowerModelStrategy p.2.1, Upper.OutputMatch.lowerModelStrategy p.2.2)

theorem public_correct {n : ℕ} [NeZero n] (A : MatrixInput n) (hA : Allowed .binary A)
    (s : ℝ) (st : TightState.S n)
    (hv : |(TightImplemented.report st).1 -
      Upper.IntervalSolver.gameValue (TightMWReadout.board (TightActualBinary.bits A))| ≤ s/2)
    (hg : Upper.IntervalSolver.fullGap (TightMWReadout.board (TightActualBinary.bits A))
      (TightImplemented.report st).2.1 (TightImplemented.report st).2.2 ≤ s) :
    Good A s .both (publicOutput st) := by
  rw [TightActualBinary.real_bits A hA] at hv hg
  exact ⟨hv,hg⟩

#print axioms of_private_rule
#print axioms public_correct
end
end Paper01.CurveJoint
