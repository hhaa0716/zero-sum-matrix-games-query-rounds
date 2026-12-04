import PromisedFamily
import EstimatorLower
import RoundBound

/-! A value estimator is tested on ordinary matrix inputs. In particular,
its accuracy assumption uses saddle values, not the unknown bit of a path.
Even the subclass with a row-only baseline and at most two exceptions per
row and column forces quadratic expected cost. -/

open MeasureTheory HiddenPath
open Paper01.Adaptive Paper01.Path Paper01.PathCollision Paper01.RandomTransfer

namespace Paper01.ValueQueryModel

abbrev MatrixInput (n : ℕ) := Fin n → Fin n → ℚ

def legal {n : ℕ} (A : MatrixInput n) : Prop :=
  (∀ i j, A i j ∈ Set.Icc (0:ℚ) 1) ∧ RowBaselineDegreeTwo A

def observe {Ω : Type*} {n : ℕ} (ask : Ω → Rule (Cell n) ℚ)
    (rounds : ℕ) (A : MatrixInput n) (ω : Ω) :=
  run (ask ω) (fun _ p => A p.1 p.2) rounds

/-- A guarantee over all promised matrices, with success evaluated against
their actual saddle values. All probabilities are over private coins. -/
structure ValueGuarantee {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (ask : Ω → Rule (Cell n) ℚ)
    (out : Ω → Transcript (Cell n) ℚ → ℝ) (rounds : ℕ) (s q : ℝ) : Prop where
  measurable_cost : ∀ A, legal A →
    Measurable (fun ω => queryCount (observe ask rounds A ω))
  integrable_cost : ∀ A, legal A →
    Integrable (fun ω => ((queryCount (observe ask rounds A ω) : ℕ) : ℝ)) μ
  expected_cost : ∀ A, legal A →
    (∫ ω, ((queryCount (observe ask rounds A ω) : ℕ) : ℝ) ∂μ) ≤ q
  measurable_success : ∀ A, legal A → ∀ v : ℚ, HasValue A v →
    MeasurableSet {ω | |out ω (observe ask rounds A ω) - (v:ℝ)| ≤ s}
  correct : ∀ A, legal A → ∀ v : ℚ, HasValue A v →
    (2/3 : ℝ) ≤ μ.real {ω | |out ω (observe ask rounds A ω) - (v:ℝ)| ≤ s}

theorem value_query_lower {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n k rounds : ℕ}
    (hk : 0 < k) (hr : rounds ≤ 2*k) (hn : 4*k+2 ≤ n) (hn' : 192*k ≤ n^2)
    (s q : ℝ) (hs : s < 1/(4*(k:ℝ)*(k+1))) (hq : 0 ≤ q)
    (ask : Ω → Rule (Cell n) ℚ) (out : Ω → Transcript (Cell n) ℚ → ℝ)
    (guarantee : ValueGuarantee μ ask out rounds s q) :
    (n:ℝ)^2 / (2304*(k:ℝ)) ≤ q := by
  let h : k+1 ≤ n := by omega
  let A (i : Estimation.FamilyInput n) : MatrixInput n :=
    fun r c => oracle (labels h i.2) i.1 (r,c)
  let v (b : Bool) : ℚ := 1/2 + (if b then 1/(2*(k:ℚ)*((k:ℚ)+1)) else 0)
  have facts (i : Estimation.FamilyInput n) := path_family_facts hk (by omega : 2*k+1<n) i.2 i.1
  have valid (i : Estimation.FamilyInput n) : legal (A i) := ⟨(facts i).1, (facts i).2.1⟩
  have val (i : Estimation.FamilyInput n) : HasValue (A i) (v i.1) := (facts i).2.2
  have exactTarget (b : Bool) : (v b : ℝ) = Estimation.target k b := by
    cases b <;> simp [v, Estimation.target]
  apply Estimation.estimator_expected_queries μ hk hr hn hn' s q hs hq ask out
  · exact fun i => guarantee.measurable_cost (A i) (valid i)
  · exact fun i => guarantee.integrable_cost (A i) (valid i)
  · exact fun i => guarantee.expected_cost (A i) (valid i)
  · intro i
    rw [← exactTarget]
    exact guarantee.measurable_success (A i) (valid i) _ (val i)
  · intro i
    rw [← exactTarget]
    exact guarantee.correct (A i) (valid i) _ (val i)

#print axioms value_query_lower

/-- First fix s and let n grow under an o(n²) expected budget. Then the
available number of adaptive batches must grow at least as 1/sqrt(s).
The solver, private rules and output may all depend on n. -/
theorem value_batch_order {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)] (rounds : ℕ) (s : ℝ)
    (hs : 0 < s) (hs' : s ≤ 1/64) (q : ℕ → ℝ)
    (budget : RoundBound.Subquadratic q) (nonneg : ∀ n, 0 ≤ q n)
    (solves : ∀ n : ℕ, 0 < n → ∃ (ask : Ω n → Rule (Cell n) ℚ)
      (out : Ω n → Transcript (Cell n) ℚ → ℝ), ValueGuarantee (μ n) ask out rounds s (q n)) :
    1/(4 * Real.sqrt s) < (rounds:ℝ) := by
  apply RoundBound.batches_for_precision s q rounds hs hs' budget
  intro k hk hgap hr
  apply RoundBound.quadratic_of_path_bound (by omega : 0 < k) (192*k+2)
  intro n hn
  obtain ⟨ask, out, hg⟩ := solves n (by omega)
  have lower : 192*k ≤ n := by omega
  have hsquare : n ≤ n^2 := by
    simpa only [pow_two] using (Nat.le_mul_self n)
  exact value_query_lower (μ n) (by omega : 0 < k) hr (by omega) (lower.trans hsquare)
    s (q n) hgap (nonneg n) ask out hg

#print axioms value_batch_order
end Paper01.ValueQueryModel
