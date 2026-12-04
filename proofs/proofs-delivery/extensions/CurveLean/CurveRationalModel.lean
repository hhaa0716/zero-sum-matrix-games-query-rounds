import CurveJointModel

/-! Compress the private tape by the finite collection of virtual inputs.
Physical inputs may range over infinitely many rational matrices. -/
namespace Paper01.CurveRational
open MeasureTheory Adaptive PathCollision ValueQueryModel BinaryReduction.WholeWindow
noncomputable section

def Available (n : ℕ) [NeZero n] (s : ℝ) (R Q : ℕ) : Prop :=
  ∃ (Ω : Type) (m : MeasurableSpace Ω), letI := m
    ∃ μ : Measure Ω, IsProbabilityMeasure μ ∧
      DiagAlgorithm.HardAlgorithm (n:=n) μ .rational .both s R Q

theorem of_virtual {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n N : ℕ} [NeZero n] (s : ℝ) (R Q : ℕ)
    (ask : Ω → Rule (Cell n) ℚ) (out : Ω → Transcript (Cell n) ℚ → Output .both n)
    (board : MatrixInput n → TightMW.Board N) (win : TightMW.Board N → Ω → Prop)
    (hm : ∀ b, MeasurableSet {z | win b z})
    (hp : ∀ b, (2/3:ℝ) ≤ μ.real {z | win b z})
    (paid : ∀ A : MatrixInput n, Allowed .rational A → ∀ z, queryCount (observe ask R A z) ≤ Q)
    (correct : ∀ A : MatrixInput n, Allowed .rational A → ∀ z, win (board A) z →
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
    (2/3:ℝ) ≤ μ.real {z | win (board A) z} := hp _
    _ = ν.real {w | win (board A) (rep w)} := (TightCompression.preserve μ win hm _).symm
    _ ≤ _ := measureReal_mono (fun w hw => correct A hA (rep w) hw)

#print axioms of_virtual
end
end Paper01.CurveRational
