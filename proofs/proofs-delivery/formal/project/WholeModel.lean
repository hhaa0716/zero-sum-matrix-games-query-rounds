import CrossOptimal

/-! The three tasks and both input classes of paper 01's five-batch
corollary, in the original public-history, private-coin query model. -/
namespace BinaryReduction.WholeWindow

open Paper01 Paper01.Adaptive Paper01.PathCollision Paper01.ValueQueryModel
open Paper01.Upper MeasureTheory
open CrossParameters
noncomputable section

inductive InputClass where
  | rational
  | binary

def Allowed {n : ℕ} (D : InputClass) (A : MatrixInput n) : Prop :=
  match D with
  | .rational => ∀ i j, A i j ∈ Set.Icc (0:ℚ) 1
  | .binary => NearModel.Binary A

private theorem binary_bounded {n : ℕ} {A : MatrixInput n}
    (h : NearModel.Binary A) (i j : Fin n) : A i j ∈ Set.Icc (0:ℚ) 1 := by
  rcases h i j with h | h <;> simp [h]

theorem binary_allowed {n : ℕ} (D : InputClass) {A : MatrixInput n}
    (h : NearModel.Binary A) : Allowed D A := by
  cases D with
  | rational => exact binary_bounded h
  | binary => exact h

theorem allowed_bounded {n : ℕ} {D : InputClass} {A : MatrixInput n}
    (h : Allowed D A) (i j : Fin n) : A i j ∈ Set.Icc (0:ℚ) 1 := by
  cases D with
  | rational => exact h i j
  | binary => exact binary_bounded h i j

inductive Task where
  | value
  | gap
  | both

def Output (t : Task) (n : ℕ) : Type :=
  match t with
  | .value => NearModel.Output .value n
  | .gap => NearModel.Output .gap n
  | .both => ℝ × NearModel.Output .gap n

def Good {n : ℕ} [NeZero n] (A : MatrixInput n) (s : ℝ) :
    (t : Task) → Output t n → Prop
  | .value, v => NearModel.Good A (s/2) .value v
  | .gap, xy => NearModel.Good A s .gap xy
  | .both, (v,xy) => NearModel.Good A (s/2) .value v ∧ NearModel.Good A s .gap xy

/-- The transcript and private tape alone determine the output. Performance
uses the original model's measurability, expected query cost, and per-input
success conditions. For the joint task there is just one success event. -/
def HasAlgorithm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ} [NeZero n]
    (D : InputClass) (t : Task) (s : ℝ) (B : ℕ) (q : ℝ) : Prop :=
  ∃ (ask : Ω → Rule (Cell n) ℚ) (out : Ω → Transcript (Cell n) ℚ → Output t n),
    ∀ A : MatrixInput n, Allowed D A → SparseMatching.Performance μ ask B A q
      {w | Good A s t (out w (observe ask B A w))}

def Family {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    (D : InputClass) (t : Task) (s : ℝ) (R : ℕ) (q : ℕ → ℝ) : Prop :=
  ∀ n (hn : 0<n), letI : NeZero n := ⟨hn.ne'⟩
    HasAlgorithm (n:=n) (μ n) D t s R (q n)

/-- One batch cap must work in every positive dimension. The algorithm
chooses its dimension-specific private randomness and near-linear budget. -/
def Admissible (D : InputClass) (t : Task) (s : ℝ) (R : ℕ) : Prop :=
  ∃ (Ω : ℕ → Type) (spaces : ∀ n, MeasurableSpace (Ω n)),
    letI := spaces
    ∃ (μ : (n : ℕ) → Measure (Ω n)), (∀ n, IsProbabilityMeasure (μ n)) ∧
      ∃ q : ℕ → ℝ, NearModel.NearLinear q ∧ Family μ D t s R q

theorem restrict_binary {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} {D : InputClass} {t : Task} {s : ℝ} {R : ℕ} {q : ℕ → ℝ}
    (h : Family μ D t s R q) : Family μ .binary t s R q := by
  intro n hn
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ask, out, ok⟩ := h n hn
  exact ⟨ask, out, fun A hA => ok A (binary_allowed D hA)⟩

private def fromReport {n : ℕ} (rep : CrossTrimmedRun.Report n) :
    (t : Task) → Output t n
  | .value => rep.value
  | .gap => (OutputMatch.lowerModelStrategy rep.row, OutputMatch.lowerModelStrategy rep.col)
  | .both => (rep.value, OutputMatch.lowerModelStrategy rep.row, OutputMatch.lowerModelStrategy rep.col)

private theorem report_good {n : ℕ} [NeZero n] {A : MatrixInput n} {s : ℝ}
    {rep : CrossTrimmedRun.Report n} (t : Task) (h : CrossMain.Good A s rep) :
    Good A s t (fromReport rep t) := by
  cases t with
  | value => exact h.1
  | gap => exact h.2
  | both => exact h

theorem algorithm (D : InputClass) (t : Task) (n : ℕ) [NeZero n]
    (s : ℝ) (hs : 0<s) (hs1 : s≤1) :
    HasAlgorithm (n:=n) (CrossCoins.law n (m n s)) D t s (rounds s) (Q n s) := by
  obtain ⟨ask, read, cert⟩ := CrossMain.complete n s hs hs1
  refine ⟨ask, fun z tr => fromReport (read z tr) t, ?_⟩
  intro A hA
  have h := cert A (allowed_bounded hA)
  apply CrossOriginalModel.performance_of_pathwise _ ask (rounds s) A (Q n s) _
    (fun z => (h.1 z).2)
  exact h.2.1.trans (measureReal_mono (fun _ hz => report_good t hz))

private abbrev tape (s : ℝ) (n : ℕ) :=
  CrossCoins.Coins (n.pred+1) (m (n.pred+1) s)

private def law (s : ℝ) (n : ℕ) : Measure (tape s n) :=
  CrossCoins.law (n.pred+1) (m (n.pred+1) s)

theorem upper (D : InputClass) (t : Task) (s : ℝ) (hs : 0<s) (hs1 : s≤1) :
    Admissible D t s (2*⌈1/s⌉₊+3) := by
  refine ⟨tape s, fun _ => inferInstance, law s, fun n => ?_,
    fun n => (Q n s : ℝ), nearlinear_budget s hs hs1, ?_⟩
  · unfold law
    infer_instance
  · intro n hn
    cases n with
    | zero => omega
    | succ d =>
      simpa only [law, Nat.pred_succ, rounds_eq] using algorithm D t (d+1) s hs hs1

end
end BinaryReduction.WholeWindow
