import GapRationalReadout
import TightValueMain

/-! Exact and approximate decoding on an input-value promise.  Both the
addresses and the decoder are fixed before the unknown binary input is given. -/
namespace Paper01.GapRationalProtocol
open MeasureTheory Filter Adaptive PathCollision ValueQueryModel BinaryReduction.WholeWindow
open GapRationalReadout
open scoped Classical
noncomputable section

abbrev val {n : ℕ} [NeZero n] (A : MatrixInput n) :=
  Upper.IntervalSolver.gameValue (fun i j => (A i j : ℝ))

/-- With target tolerance s/2, promised values lie within that distance of
some fraction of bounded denominator. s=0 requests an exact value. -/
def Promise (n : ℕ) [NeZero n] (D : ℕ) (s : ℝ) (A : MatrixInput n) : Prop :=
  ∃ r : ℝ, BoundedFraction D r ∧ |val A-r| ≤ s/2

def Available (n : ℕ) [NeZero n] (D : ℕ) (s : ℝ) (R Q : ℕ) : Prop :=
  ∃ (Ω : Type) (m : MeasurableSpace Ω), letI := m
    ∃ (μ : Measure Ω), IsProbabilityMeasure μ ∧
      ∃ (ask : Ω → Rule (Cell n) ℚ) (out : Ω → Transcript (Cell n) ℚ → ℝ),
      ∀ A, Allowed .binary A →
        (∀ z, queryCount (observe ask R A z) ≤ Q) ∧
        (Promise n D s A → Upper.SparseMatching.Performance μ ask R A Q
          {z | |out z (observe ask R A z)-val A| ≤ s/2})

private def raw {n : ℕ} (b : TightMW.Board n) : MatrixInput n :=
  fun i j => if b i j then 1 else 0

private theorem allowed_raw {n : ℕ} (b : TightMW.Board n) : Allowed .binary (raw b) := by
  intro i j
  by_cases h:b i j=true <;> simp [raw,h]

private theorem raw_bits {n : ℕ} (A : MatrixInput n) (hA : Allowed .binary A) :
    raw (TightActualBinary.bits A) = A := by
  funext i j
  rcases hA i j with h|h <;> simp [raw,TightActualBinary.bits,h]

theorem postprocess {n D R Q : ℕ} [NeZero n] (hD : 0<D) {s : ℝ}
    (hs : s ≤ precision D) (pub : TightActualBinary.Available n (precision D) R Q) :
    Available n D s R Q := by
  classical
  obtain ⟨Ω,m,μ,prob,ask,out,perf⟩ := pub
  let _ := m
  let _ := prob
  let win (b : TightMW.Board n) (z : Ω) :=
    Good (raw b) (precision D) .value (out z (observe ask R (raw b) z))
  have hm (b : TightMW.Board n) : MeasurableSet {z | win b z} :=
    (perf (raw b) (allowed_raw b)).2.mwin
  have hp (b : TightMW.Board n) : (2/3:ℝ) ≤ μ.real {z | win b z} :=
    (perf (raw b) (allowed_raw b)).2.win
  let _ : Fact (∀ b, MeasurableSet {z | win b z}) := ⟨hm⟩
  let ν := TightCompression.law μ win
  let rep := TightCompression.representative win
  let ask' (a : TightCompression.Seed win) := ask (rep a)
  let out' (a : TightCompression.Seed win) (tr : Transcript (Cell n) ℚ) :=
    decode D (out (rep a) tr)
  refine ⟨TightCompression.Seed win, inferInstance, ν, inferInstance, ask',out',?_⟩
  intro A hA
  have cap (a) : queryCount (observe ask' R A a) ≤ Q := (perf A hA).1 (rep a)
  refine ⟨cap,?_⟩
  rintro ⟨r,hr,close⟩
  apply BinaryReduction.CrossOriginalModel.performance_of_pathwise ν ask' R A Q _ cap
  calc
    (2/3:ℝ) ≤ μ.real {z | win (TightActualBinary.bits A) z} := hp _
    _ = ν.real {a | win (TightActualBinary.bits A) (rep a)} :=
      (TightCompression.preserve μ win hm _).symm
    _ ≤ _ := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro a ha
      change Good (raw (TightActualBinary.bits A)) (precision D) .value _ at ha
      rw [raw_bits A hA] at ha
      exact approximate hD hr ha close hs

theorem uniform :
    ∀ᶠ n : ℕ in atTop, ∀ D : ℕ, 0<D → ∀ s : ℝ, s ≤ precision D →
      ∃ R Q : ℕ, (∀ [NeZero n], Available n D s R Q) ∧
        (R:ℝ) ≤ 8200*(D:ℝ)^2 ∧
        (Q:ℝ) ≤ min ((n:ℝ)^2) (98400*n*Real.log n*(D:ℝ)^4) := by
  filter_upwards [TightValueMain.uniform] with n alg
  intro D hD s hs
  obtain ⟨R,Q,run,hR,hQ⟩ := alg _ (precision_pos hD) (precision_le_one hD)
  refine ⟨R,Q,fun [_inst : NeZero n] => postprocess hD hs run,?_,?_⟩
  · calc
      _ ≤ 2050 / precision D := hR
      _ = _ := by unfold precision; simp only [div_div_eq_mul_div,div_one]; ring
  · calc
      _ ≤ min ((n:ℝ)^2) (6150*n*Real.log n/precision D^2) := hQ
      _ = _ := by congr 1; unfold precision; simp only [div_pow,one_pow,div_div_eq_mul_div,div_one]; ring

#print axioms postprocess
#print axioms uniform
end
end Paper01.GapRationalProtocol
