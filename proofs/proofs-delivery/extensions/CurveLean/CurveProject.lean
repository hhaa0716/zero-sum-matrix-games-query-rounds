import CurveJointModel

/-! A measurable joint event need not make its coordinate events measurable on
the original tape. On a finite binary input class a finite signature avoids
this issue and retains pathwise bills for every representative. -/
namespace Paper01.CurveJoint
open MeasureTheory Adaptive PathCollision ValueQueryModel BinaryReduction.WholeWindow
open scoped Classical
noncomputable section

private def ofBits {n : ℕ} (b : TightMW.Board n) : MatrixInput n :=
  fun i j => if b i j then 1 else 0

private theorem admissible_bits {n : ℕ} (b : TightMW.Board n) : Allowed .binary (ofBits b) := by
  intro i j
  cases h : b i j <;> simp [ofBits,h]

private theorem back {n : ℕ} (A : MatrixInput n) (hA : Allowed .binary A) :
    ofBits (TightActualBinary.bits A) = A := by
  funext i j
  rcases hA i j with eq | eq <;> simp [ofBits,TightActualBinary.bits,eq]

private def coord {n : ℕ} (p : Output .both n) : (t : Task) → Output t n
  | .value => p.1
  | .gap => p.2
  | .both => p

private theorem coord_good {n : ℕ} [NeZero n] (A : MatrixInput n) (s : ℝ)
    (p : Output .both n) (ok : Good A s .both p) (t : Task) :
    Good A s t (coord p t) := by
  rcases p with ⟨v,xy⟩
  cases t with
  | value => exact ok.1
  | gap => exact ok.2
  | both => exact ok

theorem project {n : ℕ} [NeZero n] {s : ℝ} {R Q : ℕ} (h : Available n s R Q) (t : Task) :
    ∃ (Ω : Type) (m : MeasurableSpace Ω), letI := m
      ∃ μ : Measure Ω, IsProbabilityMeasure μ ∧
        DiagAlgorithm.HardAlgorithm (n:=n) μ .binary t s R Q := by
  obtain ⟨Ω,m,μ,prob,ask,out,run⟩ := h
  let := m
  let := prob
  let win (b : TightMW.Board n) (z : Ω) :=
    Good (ofBits b) s .both (out z (observe ask R (ofBits b) z))
  have hm (b : TightMW.Board n) : MeasurableSet {z | win b z} :=
    (run (ofBits b) (admissible_bits b)).2.mwin
  have hp (b : TightMW.Board n) : (2/3:ℝ) ≤ μ.real {z | win b z} :=
    (run (ofBits b) (admissible_bits b)).2.win
  let : Fact (∀ b, MeasurableSet {z | win b z}) := ⟨hm⟩
  let ν := TightCompression.law μ win
  let rep := TightCompression.representative win
  let ask' (w : TightCompression.Seed win) := ask (rep w)
  let out' (w : TightCompression.Seed win) (tr : Transcript (Cell n) ℚ) := coord (out (rep w) tr) t
  refine ⟨TightCompression.Seed win, inferInstance, ν, inferInstance, ask', out', ?_⟩
  intro A hA
  have cost (w : TightCompression.Seed win) : queryCount (observe ask' R A w) ≤ Q :=
    (run A hA).1 (rep w)
  refine ⟨cost, BinaryReduction.CrossOriginalModel.performance_of_pathwise ν ask' R A Q _ cost ?_⟩
  calc
    (2/3:ℝ) ≤ μ.real {z | win (TightActualBinary.bits A) z} := hp _
    _ = ν.real {w | win (TightActualBinary.bits A) (rep w)} :=
      (TightCompression.preserve μ win hm _).symm
    _ ≤ _ := by
      refine measureReal_mono ?_
      intro w hw
      change Good (ofBits (TightActualBinary.bits A)) s .both
        (out (rep w) (observe ask R (ofBits (TightActualBinary.bits A)) (rep w))) at hw
      rw [back A hA] at hw
      exact coord_good _ _ _ hw _

#print axioms project
end
end Paper01.CurveJoint
