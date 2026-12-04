import PairSharperScale
import PairExpected
import PairBase

/-! Use the strict truncation threshold to exclude an expected-cost protocol
at a single power dimension. This interface keeps the two output tasks distinct. -/
namespace Paper01.PairSharperTransfer
open PairSharperScale NearModel BinaryReduction.PairExpected MeasureTheory
open Filter
open scoped Classical
noncomputable section
set_option exponentiation.threshold 10000

def collision (N B : ℕ) : ℝ := (B:ℝ)*(201/((dimension N:ℝ)*(N:ℝ)^5))
def badDensity (N : ℕ) : ℝ :=
  (dimension N:ℝ)*Real.exp (-(smallRows N:ℝ)/(2*(colors N:ℝ)^2))
def hiddenMass (N : ℕ) : ℝ :=
  (smallRows N:ℝ)*(colors N:ℝ)/(largeRows N:ℝ)*(20000/99:ℝ)

theorem dimension_pos {N : ℕ} (hN : 2≤N) : 0<dimension N := Nat.pow_pos (by omega)
theorem colors_pos {N : ℕ} (hN : 2≤N) : 0<colors N := Nat.pow_pos (by omega)

def Certificates (N R B : ℕ) (hN : 2≤N) : Prop :=
  letI : NeZero (dimension N) := ⟨(dimension_pos hN).ne'⟩
  letI : NeZero (colors N) := ⟨(colors_pos hN).ne'⟩
  let board := PairBase.board (n:=dimension N) (d:=colors N)
    99 (size N) (largeRows N) (smallRows N)
  HardAt .value (1/200) R B
    (fun z : Bool × PairBase.World (dimension N) (colors N) => board z.1 z.2)
    (1/2 + collision N B + badDensity N) ∧
  HardAt .gap (1/100) R B (board true) (collision N B + badDensity N + hiddenMass N)

theorem budget_small :
    ∀ᶠ N : ℕ in atTop, 2≤N ∧ ∀ q : ℝ, 0≤q →
      q ≤ (dimension N:ℝ)^(1+1/990:ℝ)/100000 →
      collision N ⌈12*q⌉₊ + badDensity N + hiddenMass N < 1/12 := by
  filter_upwards [admissible_cost,eventually_ge_atTop (2:ℕ)] with N h h2
  refine ⟨h2,?_⟩
  intro q hq bound
  obtain ⟨density,mass⟩ := residuals h2
  have bd : badDensity N = (N:ℝ)^4950*Real.exp (-(N:ℝ)^100/2) := by
    unfold badDensity dimension
    rw [Nat.cast_pow,←density]
    congr 2
    ring
  have hd : hiddenMass N = (20000/99:ℝ)/(N:ℝ)^100 := by
    rw [hiddenMass,mass]
    ring
  simpa only [collision,bd,hd] using h q hq bound

theorem lower_of_certificates {N R : ℕ} (hN : 2≤N) (q : ℝ) (hq : 0≤q)
    (guarantee : ∀ v : ℝ, 0≤v → v ≤ (dimension N:ℝ)^(1+1/990:ℝ)/100000 →
      collision N ⌈12*v⌉₊ + badDensity N + hiddenMass N < 1/12)
    (cert : Certificates N R ⌈12*q⌉₊ hN) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    letI : NeZero (dimension N) := ⟨(dimension_pos hN).ne'⟩
    (HasAlgorithm (n:=dimension N) μ .value (1/200) R q ∨
      HasAlgorithm (n:=dimension N) μ .gap (1/100) R q) →
      (dimension N:ℝ)^(1+1/990:ℝ)/100000 < q := by
  let : NeZero (dimension N) := ⟨(dimension_pos hN).ne'⟩
  let : NeZero (colors N) := ⟨(colors_pos hN).ne'⟩
  let A := PairBase.board (n:=dimension N) (d:=colors N) 99 (size N) (largeRows N) (smallRows N)
  have valid (bit : Bool) (w : PairBase.World (dimension N) (colors N)) :
      Binary (A bit w) := PairBase.binary 99 (size N) (largeRows N) (smallRows N) bit w
  intro alg
  by_contra! bound
  have low := guarantee q hq bound
  have hm : 0≤hiddenMass N := by
    unfold hiddenMass
    exact mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)) (by norm_num)
  rcases alg with val | gap
  · exact no_algorithm .value (1/200) R q _
      (fun z : Bool × PairBase.World (dimension N) (colors N) => A z.1 z.2)
      (fun z => valid z.1 z.2) cert.1 (by linarith) μ val
  · exact no_algorithm .gap (1/100) R q _ (A true)
      (valid true) cert.2 (by linarith) μ gap

#print axioms budget_small
#print axioms lower_of_certificates
end
end Paper01.PairSharperTransfer
