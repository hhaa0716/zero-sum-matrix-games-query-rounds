import OriginalQueryUpper
import SparseRates
import HardClass
import OutputMatch

/-! Square-root batch complexity under subquadratic entry queries, for the
original sparse promise at any fixed degree d ≥ 2. The upper side constructs
one deterministic strategy for every positive board size. On the lower side
even randomized estimators or ordinary equilibrium finders are covered. -/
namespace Paper01.Upper.SparseMatching
open MeasureTheory HiddenPath.RoundBound HiddenPath.Search
open Paper01.Adaptive Paper01.PathCollision Paper01.ValueQueryModel Paper01.SearchQueryModel
open IntervalSolver

universe u

noncomputable def entryBudget (d : ℕ) (s : ℝ) (n : ℕ) : ℝ :=
  min ((n:ℝ)^2) (SparseRates.entryConstant*n*(d:ℝ)^2*s^(-(3/2):ℝ))

/-- Deterministic joint search and estimation under an upper bound on batches
independent of the board size. The actual rule and decoders precede the input
quantifier and receive only its transcript. -/
def Achievable (d : ℕ) (s B : ℝ) (q : ℕ → ℝ) : Prop :=
  ∀ (n : ℕ) (hn : 0<n), letI : NeZero n := ⟨hn.ne'⟩
    ∃ (T : ℕ) (rule : Rule (Cell n) ℚ)
      (row col : Transcript (Cell n) ℚ → Mix (Fin n))
      (estimate : Transcript (Cell n) ℚ → ℝ), (T:ℝ) ≤ B ∧
      ∀ A : MatrixInput n, Baseline.RealSparse A d →
        let tr := run rule (fun _ cell => A cell.1 cell.2) T
        let Ar := fun i j => (A i j : ℝ)
        fullGap Ar (row tr) (col tr) ≤ s ∧
        OrdinaryNash Ar (OutputMatch.lowerModelStrategy (row tr))
          (OutputMatch.lowerModelStrategy (col tr)) s ∧
        |estimate tr - gameValue Ar| ≤ s/2 ∧ (queryCount tr:ℝ) ≤ q n

/-- The same private-coin model as the hidden-path lower bound.
Performance is tested separately on every promised input. -/
structure Performance {Ω : Type u} [MeasurableSpace Ω] {n : ℕ} (μ : Measure Ω)
    (ask : Ω → Rule (Cell n) ℚ) (B : ℕ) (A : MatrixInput n) (q : ℝ) (wins : Set Ω) : Prop where
  mcost : Measurable (fun w => queryCount (observe ask B A w))
  icost : Integrable (fun w => (queryCount (observe ask B A w):ℝ)) μ
  cost : (∫ w, (queryCount (observe ask B A w):ℝ) ∂μ) ≤ q
  mwin : MeasurableSet wins
  win : (2/3:ℝ) ≤ μ.real wins

def SearchFamily {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    (d B : ℕ) (s : ℝ) (q : ℕ → ℝ) : Prop :=
  ∀ n, 0<n → ∃ (ask : Ω n → Rule (Cell n) ℚ) (row col : Ω n → RowOutput n),
    ∀ A, Nonempty (Baseline.RealSparse A d) →
      Performance (μ n) ask B A (q n) {w | OrdinaryNash (fun i j => (A i j:ℝ))
        (row w (observe ask B A w)) (col w (observe ask B A w)) s}

def ValueFamily {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    (d B : ℕ) (s : ℝ) (q : ℕ → ℝ) : Prop :=
  ∀ n, 0<n → ∃ (ask : Ω n → Rule (Cell n) ℚ) (out : Ω n → Transcript (Cell n) ℚ → ℝ),
    ∀ A, Nonempty (Baseline.RealSparse A d) →
      Performance (μ n) ask B A (q n) {w | |out w (observe ask B A w) -
        gameValue (fun i j => (A i j:ℝ))| ≤ s}

/-- Random private tapes, algorithms, and output maps may all vary with n.
The lower bound applies to each of the weaker tasks by itself. -/
def Necessary (d : ℕ) (s lower : ℝ) : Prop :=
  ∀ {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (B : ℕ) (q : ℕ → ℝ), Subquadratic q → (∀ n, 0 ≤ q n) →
    (SearchFamily μ d B s q ∨ ValueFamily μ d B s q) → lower < (B:ℝ)

theorem lower_for_original_class (d : ℕ) (hd : 2 ≤ d) (s : ℝ)
    (hs : 0 < s) (hs1 : s ≤ 1/64) : Necessary.{u} d s (1/(4*Real.sqrt s)) := by
  intro Ω m μ isProb B q sub nonneg either
  rcases either with search | estimate
  · apply search_batch_order μ q B s hs hs1 sub
    intro n hn
    obtain ⟨ask,row,col,h⟩ := search n hn
    let hA (A : MatrixInput n) (valid : legal A) := h A (HardClass.legal_is_sparse valid hd)
    exact ⟨ask,row,col,⟨fun A va => (hA A va).mcost,fun A va => (hA A va).icost,
      fun A va => (hA A va).cost, fun A va => (hA A va).mwin,fun A va => (hA A va).win⟩⟩
  · apply value_batch_order μ B s hs hs1 q sub nonneg
    intro n hn
    obtain ⟨ask,out,h⟩ := estimate n hn
    let hA (A : MatrixInput n) (valid : legal A) := h A (HardClass.legal_is_sparse valid hd)
    refine ⟨ask,out,⟨fun A va => (hA A va).mcost,fun A va => (hA A va).icost,
      fun A va => (hA A va).cost,?_,?_⟩⟩
    · intro A va v cert
      rw [← OutputMatch.certified_value cert]
      exact (hA A va).mwin
    · intro A va v cert
      rw [← OutputMatch.certified_value cert]
      exact (hA A va).win

/-- At fixed precision the constructed solver has o(n²) worst-input cost.
As s goes to zero its batch cap has the same exponent as the lower bound
for even one of the two tasks. The constants are independent of d and s. -/
theorem square_root_matching (d : ℕ) (hd : 2 ≤ d) (s : ℝ)
    (hs : 0 < s) (hs1 : s ≤ 1/64) :
    (0 < SparseRates.batchConstant ∧ 0 < SparseRates.entryConstant) ∧
    Subquadratic (entryBudget d s) ∧
    Achievable d s (SparseRates.batchConstant/Real.sqrt s) (entryBudget d s) ∧
    Necessary.{u} d s (1/(4*Real.sqrt s)) := by
  have eqB : entryBudget d s = fun n : ℕ => min ((n:ℝ)^2) (SparseOuter.entriesBound n d s) := by
    funext n
    rw [entryBudget, SparseRates.entry_rate n d s hs]
  refine ⟨SparseRates.positive_constants,eqB ▸ SparseRates.capped_entries_subquadratic d s hs,
    ?_,lower_for_original_class d hd s hs hs1⟩
  intro n hn
  let _ : NeZero n := ⟨hn.ne'⟩
  obtain ⟨T,rule,row,col,est,hT,done⟩ := OriginalQueryUpper.sparse_query_upper hn d (by omega)
    s hs (by linarith)
  refine ⟨T,rule,row,col,est,?_,?_⟩
  · simpa only [SparseRates.batch_rate] using hT
  · intro A promise
    obtain ⟨gap,val,cost⟩ := done A promise
    exact ⟨gap,OutputMatch.fullGap_implies_ordinary _ _ _ _ gap,val,eqB ▸ cost⟩

#print axioms lower_for_original_class
#print axioms square_root_matching
end Paper01.Upper.SparseMatching
