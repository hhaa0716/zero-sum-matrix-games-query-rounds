import ValueQueryModel
import RoundBound
import SearchLower

/-! Search with real mixed strategies on promised input matrices. For the
degree-two subclass a subquadratic expected entry budget forces square-root
batch complexity in the reciprocal accuracy. -/

open MeasureTheory HiddenPath.Search HiddenPath.RoundBound
open Paper01.Adaptive Paper01.Path Paper01.PathCollision Paper01.RandomTransfer
open Paper01.ValueQueryModel Paper01.SearchLower

namespace Paper01.SearchQueryModel

/-- The actual real-weight output on a legal matrix must satisfy both ordinary
Nash deviation inequalities. Only the genuine success and cost events of the
uncapped algorithm enter this query-model interface. -/
structure SearchGuarantee {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (ask : Ω → Rule (Cell n) ℚ) (row col : Ω → RowOutput n)
    (rounds : ℕ) (s q : ℝ) : Prop where
  measurable_cost : ∀ A, legal A →
    Measurable (fun ω => queryCount (observe ask rounds A ω))
  integrable_cost : ∀ A, legal A →
    Integrable (fun ω => (queryCount (observe ask rounds A ω) : ℝ)) μ
  expected_cost : ∀ A, legal A →
    (∫ ω, (queryCount (observe ask rounds A ω) : ℝ) ∂μ) ≤ q
  measurable_success : ∀ A, legal A → MeasurableSet
    {ω | OrdinaryNash (fun i j => (A i j : ℝ))
      (row ω (observe ask rounds A ω)) (col ω (observe ask rounds A ω)) s}
  correct : ∀ A, legal A → (2/3 : ℝ) ≤ μ.real
    {ω | OrdinaryNash (fun i j => (A i j : ℝ))
      (row ω (observe ask rounds A ω)) (col ω (observe ask rounds A ω)) s}

/-- A fixed-path-length lower bound; a common input dimension threshold is
not required for distinct precisions and path lengths. -/
theorem search_query_lower {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {k n rounds : ℕ}
    (hk : 0 < k) (hr : rounds ≤ 2*k) (s q : ℝ)
    (hs : s < 1/(4*(k:ℝ)*(k+1))) (hn : sizeThreshold k s ≤ n)
    (ask : Ω → Rule (Cell n) ℚ) (row col : Ω → RowOutput n)
    (guarantee : SearchGuarantee μ ask row col rounds s q) :
    (n:ℝ)^2 / (2304*(k:ℝ)) ≤ q := by
  have hdim := (sufficient_size hk hs hn).1
  cases k with
  | zero => omega
  | succ m =>
    let A (w : World n) : MatrixInput n := fun i j => enabledInput hdim w (i,j)
    have valid (w : World n) : legal (A w) :=
      ⟨(path_family_facts hk hdim w true).1, (path_family_facts hk hdim w true).2.1⟩
    have hs' : s < 1/(4*((m:ℝ)+1)*((m:ℝ)+2)) := by
      push_cast at hs
      convert hs using 1
      ring
    simp only [Nat.cast_succ]
    apply randomized_search_lower μ hdim hr ask row col s q hs' hn
    · exact fun w => guarantee.measurable_cost (A w) (valid w)
    · exact fun w => guarantee.integrable_cost (A w) (valid w)
    · exact fun w => guarantee.expected_cost (A w) (valid w)
    · exact fun w => guarantee.measurable_success (A w) (valid w)
    · exact fun w => guarantee.correct (A w) (valid w)

/-- Article 01, §8, batch lower bound for ordinary approximate-equilibrium
search. Fix the precision, then let n grow. Even allowing dimension-specific
algorithms, output rules, and private-tape distributions, their common batch
budget must exceed 1/(4√s) when expected query costs are o(n²). -/
theorem search_batch_order {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (q : ℕ → ℝ) (B : ℕ) (s : ℝ) (hs : 0 < s) (hsmall : s ≤ 1/64)
    (hsub : Subquadratic q)
    (solves : ∀ n : ℕ, 0 < n → ∃ (ask : Ω n → Rule (Cell n) ℚ)
      (row col : Ω n → RowOutput n), SearchGuarantee (μ n) ask row col B s (q n)) :
    1/(4*Real.sqrt s) < (B:ℝ) := by
  apply batches_for_precision s q B hs hsmall hsub
  intro k hk hgap hb
  apply quadratic_of_path_bound hk (sizeThreshold k s)
  intro n hn
  have hdim := (sufficient_size hk hgap hn).1
  obtain ⟨ask, row, col, hg⟩ := solves n (by omega)
  exact search_query_lower (μ n) hk hb s (q n) hgap hn
    ask row col hg

#print axioms search_query_lower
#print axioms search_batch_order

end Paper01.SearchQueryModel
