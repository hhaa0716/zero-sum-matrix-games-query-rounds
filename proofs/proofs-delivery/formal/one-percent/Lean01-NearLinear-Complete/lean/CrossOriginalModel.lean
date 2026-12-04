import CrossMain
import NearModel

/-! Integration with the exact performance records of paper 01, §10.
The same compiled private-coin query rule certifies both original tasks. -/
namespace BinaryReduction.CrossOriginalModel

open Paper01 Paper01.Adaptive Paper01.PathCollision Paper01.ValueQueryModel
open Paper01.Upper Paper01.Upper.IntervalSolver MeasureTheory
open scoped Classical
noncomputable section

/-- A pathwise hard cap on a finite private-coin space implies each
measurability, integrability and expectation condition in the original record. -/
theorem performance_of_pathwise {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (ask : Ω → Rule (Cell n) ℚ) (rounds : ℕ)
    (A : MatrixInput n) (q : ℕ) (win : Set Ω)
    (cost : ∀ w, queryCount (observe ask rounds A w) ≤ q)
    (success : (2/3 : ℝ) ≤ μ.real win) :
    SparseMatching.Performance μ ask rounds A q win := by
  refine ⟨measurable_of_finite _, Integrable.of_finite, ?_,
    (Set.toFinite win).measurableSet, success⟩
  calc
    (∫ w, (queryCount (observe ask rounds A w) : ℝ) ∂μ)
        ≤ ∫ _ : Ω, (q:ℝ) ∂μ :=
      integral_mono Integrable.of_finite (integrable_const _) fun w => Nat.cast_le.mpr (cost w)
    _ = q := by simp

private theorem unit_of_binary {n : ℕ} {A : MatrixInput n} (hA : NearModel.Binary A)
    (i j : Fin n) : A i j ∈ Set.Icc (0:ℚ) 1 := by
  rcases hA i j with h | h <;> simp [h]

/-- Specialize the all-bounded-matrix joint theorem to §10's binary inputs
and its original output types, retaining the same number of rounds and
the same worst-input expected-budget parameter for each marginal task. -/
theorem paper01_tasks (n : ℕ) [NeZero n] (s : ℝ) (hs : 0<s) (hs1 : s≤1) :
    NearModel.HasAlgorithm (n:=n) (CrossCoins.law n (CrossParameters.m n s))
      .value (s/2) (CrossParameters.rounds s) (CrossParameters.Q n s) ∧
    NearModel.HasAlgorithm (n:=n) (CrossCoins.law n (CrossParameters.m n s))
      .gap s (CrossParameters.rounds s) (CrossParameters.Q n s) := by
  obtain ⟨ask, read, cert⟩ := CrossMain.complete n s hs hs1
  let μ := CrossCoins.law n (CrossParameters.m n s)
  let B := CrossParameters.rounds s
  let Q := CrossParameters.Q n s
  have marginal (A : MatrixInput n) (hA : NearModel.Binary A) (ev : Set (CrossMain.Seed n s))
      (incl : {z | CrossMain.Good A s (read z (CrossMain.trace ask A z))} ⊆ ev) :
      SparseMatching.Performance μ ask B A Q ev := by
    have h := cert A (unit_of_binary hA)
    exact performance_of_pathwise μ ask B A Q ev (fun z => (h.1 z).2)
      (h.2.1.trans (measureReal_mono incl))
  constructor
  · refine ⟨ask, fun z tr => (read z tr).value, fun A hA => marginal A hA _ ?_⟩
    exact fun _ hz => hz.1
  · refine ⟨ask, fun z tr =>
        (OutputMatch.lowerModelStrategy (read z tr).row, OutputMatch.lowerModelStrategy (read z tr).col),
      fun A hA => marginal A hA _ ?_⟩
    exact fun _ hz => hz.2

theorem value_algorithm (n : ℕ) [NeZero n] (s : ℝ) (hs : 0<s) (hs1 : s≤1) :
    NearModel.HasAlgorithm (n:=n) (CrossCoins.law n (CrossParameters.m n s))
      .value (s/2) (CrossParameters.rounds s) (CrossParameters.Q n s) :=
  (paper01_tasks n s hs hs1).1

theorem gap_algorithm (n : ℕ) [NeZero n] (s : ℝ) (hs : 0<s) (hs1 : s≤1) :
    NearModel.HasAlgorithm (n:=n) (CrossCoins.law n (CrossParameters.m n s))
      .gap s (CrossParameters.rounds s) (CrossParameters.Q n s) :=
  (paper01_tasks n s hs hs1).2

#print axioms performance_of_pathwise
#print axioms paper01_tasks
#print axioms value_algorithm
#print axioms gap_algorithm
end
end BinaryReduction.CrossOriginalModel
