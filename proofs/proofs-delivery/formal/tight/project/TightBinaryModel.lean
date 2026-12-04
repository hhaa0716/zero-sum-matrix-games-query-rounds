import DiagAlgorithm
import TightCompression
import TightMWReadout

/-! Transfer a private-tape valuation protocol on binary inputs into the
paper's original performance record. A single finite encoding of each tape
records its success on all binary boards. The protocol is replayed with one
representative tape per encoding. -/
namespace Paper01.TightActualBinary

open MeasureTheory Adaptive ValueQueryModel PathCollision BinaryReduction.WholeWindow
open scoped Classical
noncomputable section

def Available (n : ℕ) [NeZero n] (s : ℝ) (R Q : ℕ) : Prop :=
  ∃ (Ω : Type) (m : MeasurableSpace Ω), letI := m
    ∃ μ : Measure Ω, IsProbabilityMeasure μ ∧
      DiagAlgorithm.HardAlgorithm (n:=n) μ .binary .value s R Q

def bits {n : ℕ} (A : MatrixInput n) : TightMW.Board n :=
  fun i j => decide (A i j = 1)

theorem real_bits {n : ℕ} (A : MatrixInput n) (hA : Allowed .binary A) :
    TightMWReadout.board (bits A) = fun i j => (A i j : ℝ) := by
  funext i j
  rcases hA i j with h | h <;> simp [TightMWReadout.board, bits, h]

/-- The hard cost bound holds on every original tape, including on all
representatives of seed classes. Event measurability on the finite quotient
then supplies the full expected-cost performance record. -/
theorem of_private_rule {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} [NeZero n] (s : ℝ) (R Q : ℕ)
    (ask : Ω → Rule (Cell n) ℚ) (out : Ω → Transcript (Cell n) ℚ → ℝ)
    (win : TightMW.Board n → Ω → Prop)
    (hm : ∀ b, MeasurableSet {z | win b z})
    (hp : ∀ b, (2/3:ℝ) ≤ μ.real {z | win b z})
    (paid : ∀ A : MatrixInput n, Allowed .binary A → ∀ z, queryCount (observe ask R A z) ≤ Q)
    (correct : ∀ A : MatrixInput n, Allowed .binary A → ∀ z, win (bits A) z →
      Good A s .value (out z (observe ask R A z))) : Available n s R Q := by
  let : Fact (∀ b, MeasurableSet {z | win b z}) := ⟨hm⟩
  let ν := TightCompression.law μ win
  let rep := TightCompression.representative win
  let ask' (a : TightCompression.Seed win) := ask (rep a)
  let out' (a : TightCompression.Seed win) := out (rep a)
  refine ⟨TightCompression.Seed win, inferInstance, ν, inferInstance, ask', out', ?_⟩
  intro A hA
  have cost (a : TightCompression.Seed win) : queryCount (observe ask' R A a) ≤ Q :=
    paid A hA (rep a)
  refine ⟨cost, BinaryReduction.CrossOriginalModel.performance_of_pathwise
    ν ask' R A Q _ cost ?_⟩
  calc
    (2/3:ℝ) ≤ μ.real {z | win (bits A) z} := hp (bits A)
    _ = ν.real {a | win (bits A) (rep a)} := (TightCompression.preserve μ win hm (bits A)).symm
    _ ≤ _ := measureReal_mono (fun a ha => correct A hA (rep a) ha)

#print axioms of_private_rule
end
end Paper01.TightActualBinary
