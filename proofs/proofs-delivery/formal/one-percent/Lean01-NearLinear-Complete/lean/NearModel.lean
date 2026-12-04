import SparseMatching

/-! Original entry-query model for section 10. Success is tested independently
on every binary rational matrix. Each task has precisely its own output type. -/
namespace Paper01.NearModel
open MeasureTheory HiddenPath.Search
open Paper01.Adaptive Paper01.PathCollision Paper01.ValueQueryModel
open Paper01.Upper Paper01.Upper.IntervalSolver

inductive Task where
  | gap
  | ordinary
  | value
  deriving DecidableEq

def Output (t : Task) (n : ℕ) : Type :=
  match t with
  | .gap | .ordinary => Mixed (Fin n) × Mixed (Fin n)
  | .value => ℝ

def Binary {n : ℕ} (A : MatrixInput n) : Prop := ∀ i j, A i j = 0 ∨ A i j = 1

def Good {n : ℕ} [NeZero n] (A : MatrixInput n) (ε : ℝ) :
    (t : Task) → Output t n → Prop
  | .gap, (x,y) => fullGap (fun i j => (A i j:ℝ))
      (OutputMatch.upperModelStrategy x) (OutputMatch.upperModelStrategy y) ≤ ε
  | .ordinary, (x,y) => OrdinaryNash (fun i j => (A i j:ℝ)) x y ε
  | .value, v => |(show ℝ from v)-gameValue (fun i j => (A i j:ℝ))| ≤ ε

/-- Per-input private-coin guarantee, with no constraint on computation
between batches. Rules and decoders are fixed before the oracle is selected. -/
def HasAlgorithm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ} [NeZero n]
    (t : Task) (ε : ℝ) (B : ℕ) (q : ℝ) : Prop :=
  ∃ (ask : Ω → Rule (Cell n) ℚ) (out : Ω → Transcript (Cell n) ℚ → Output t n),
    ∀ A : MatrixInput n, Binary A → SparseMatching.Performance μ ask B A q
      {w | Good A ε t (out w (observe ask B A w))}

/-- Dimensions can have unrelated random tapes and separate batch caps. -/
def Family {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    (t : Task) (ε : ℝ) (B : ℕ → ℕ) (q : ℕ → ℝ) : Prop :=
  ∀ n (hn : 0<n), letI : NeZero n := ⟨hn.ne'⟩
    HasAlgorithm (n:=n) (μ n) t ε (B n) (q n)

/-- The parameter that multiplies r in the hidden-family output test. -/
def factor : Task → ℝ
  | .gap => 1
  | .ordinary | .value => 2

/-- A fixed positive slack in the exponent is allowed only finitely often. -/
def NearLinear (q : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, q n ≤ (n:ℝ)^(1+δ)

/-- An eventually uniform constant at the requested fixed exponent. -/
def PowerLower (q : ℕ → ℝ) (e : ℝ) : Prop :=
  ∃ c : ℝ, 0<c ∧ ∃ N : ℕ, ∀ n ≥ N, c*(n:ℝ)^e ≤ q n

end Paper01.NearModel

