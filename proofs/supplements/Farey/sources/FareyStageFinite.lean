import FareyTightStage

/-! A finite random tape for each stage. We only compress the simultaneous
width tests on all binary boards. Every deterministic guarantee transfers
to every representative, even when its width test fails. Every later
observable of this tape (in particular an early-stop decision) is measurable. -/
namespace Paper01.FareyStageFinite
open Adaptive ValueQueryModel PathCollision BinaryReduction.WholeWindow
open Upper.IntervalSolver MeasureTheory
open scoped Classical
noncomputable section

structure Stage (n : ℕ) [NeZero n] (s : ℝ) (R Q : ℕ) where
  Ω : Type
  [tapeFintype : Fintype Ω]
  [tapeMeasurable : MeasurableSpace Ω]
  [tapeSingleton : MeasurableSingletonClass Ω]
  law : Measure Ω
  [lawProb : IsProbabilityMeasure law]
  ask : Ω → Rule (Cell n) ℚ
  out : Ω → Transcript (Cell n) ℚ → ℝ × ℝ
  path : ∀ A : MatrixInput n, Allowed .binary A → ∀ z,
    let I := out z (observe ask R A z)
    let v := gameValue (fun i j => (A i j : ℝ))
    queryCount (observe ask R A z) ≤ Q ∧ I.1 ≤ v ∧ v ≤ I.2
  probability : ∀ A : MatrixInput n, Allowed .binary A →
    5/6 ≤ law.real {z | let I := out z (observe ask R A z); I.2 - I.1 ≤ s}

attribute [instance] Stage.tapeFintype Stage.tapeMeasurable Stage.tapeSingleton Stage.lawProb

private def raw {n : ℕ} (b : TightMW.Board n) : MatrixInput n :=
  fun i j => if b i j then 1 else 0

private theorem allowed_raw {n : ℕ} (b : TightMW.Board n) : Allowed .binary (raw b) := by
  intro i j
  by_cases h : b i j = true <;> simp [raw,h]

private theorem raw_bits {n : ℕ} (A : MatrixInput n) (hA : Allowed .binary A) :
    raw (TightActualBinary.bits A) = A := by
  funext i j
  rcases hA i j with h|h <;> simp [raw,TightActualBinary.bits,h]

theorem compress {n R Q : ℕ} [NeZero n] {s : ℝ}
    (h : FareyTightStage.Available n s R Q) : Nonempty (Stage n s R Q) := by
  classical
  obtain ⟨Ω,m,μ,pr,ask,out,perf⟩ := h
  let _ := m
  let _ := pr
  let test (b : TightMW.Board n) (z : Ω) :=
    let I := out z (observe ask R (raw b) z)
    I.2 - I.1 ≤ s
  have hm (b : TightMW.Board n) : MeasurableSet {z | test b z} :=
    (perf (raw b) (allowed_raw b)).2.1
  let _ : Fact (∀ b, MeasurableSet {z | test b z}) := ⟨hm⟩
  let rep := TightCompression.representative test
  let ν := TightCompression.law μ test
  refine ⟨{ Ω := TightCompression.Seed test, tapeFintype := Fintype.ofFinite _,
            law := ν, ask := fun z => ask (rep z), out := fun z => out (rep z),
            path := ?_, probability := ?_ }⟩
  · intro A hA z
    exact (perf A hA).1 (rep z)
  · intro A hA
    have same := TightCompression.preserve μ test hm (TightActualBinary.bits A)
    have hprob := (perf (raw (TightActualBinary.bits A)) (allowed_raw _)).2.2
    change 5/6 ≤ μ.real {z | test (TightActualBinary.bits A) z} at hprob
    rw [← same] at hprob
    change 5/6 ≤ ν.real {a | let I := out (rep a) (observe ask R
      (raw (TightActualBinary.bits A)) (rep a)); I.2 - I.1 ≤ s} at hprob
    rw [raw_bits A hA] at hprob
    exact hprob

/-- At all sufficiently large dimensions, choose finite stage laws and
decoders *before* the board, including for a whole schedule of precisions. -/
theorem uniform :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ s : ℝ, 0<s → s≤1 →
      ∃ R Q : ℕ, (∀ [NeZero n], Nonempty (Stage n s R Q)) ∧
        (R:ℝ) ≤ 2050/s ∧ (Q:ℝ) ≤ min ((n:ℝ)^2) (6150*n*Real.log n/s^2) := by
  filter_upwards [FareyTightStage.uniform] with n alg
  intro s hs hs1
  obtain ⟨R,Q,h,hr,hq⟩ := alg s hs hs1
  exact ⟨R,Q,fun [_inst : NeZero n] => compress h,hr,hq⟩

#print axioms compress
#print axioms uniform
end
end Paper01.FareyStageFinite
