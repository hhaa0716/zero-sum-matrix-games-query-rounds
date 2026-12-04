import NearModel

/-! At the one-sided endpoint threshold the fixed midpoint succeeds on every tape. -/
namespace Paper01.GapEndLowerTrivial
open MeasureTheory Adaptive PathCollision ValueQueryModel NearModel Upper.IntervalSolver
noncomputable section

def ask {Ω : Type*} {n : ℕ} : Ω → Rule (Cell n) ℚ := fun _ _ _ => []

def out {Ω : Type*} {n : ℕ} (x : ℝ) : Ω → Transcript (Cell n) ℚ → ℝ :=
  fun _ _ => 1/(2*x)

theorem pathwise_zero {Ω : Type*} {n : ℕ} (A : MatrixInput n) (w : Ω) :
    (observe ask 0 A w).length = 0 ∧ queryCount (observe ask 0 A w) = 0 :=
  ⟨rfl,rfl⟩

theorem all_tapes {Ω : Type*} {n : ℕ} [NeZero n] {x : ℝ} (hx : 0<x)
    (A : MatrixInput n) (hv : gameValue (fun i j => (A i j:ℝ)) ∈ Set.Icc (0:ℝ) (1/x)) :
    {w : Ω | Good A (1/(2*x)) .value (out x w (observe ask 0 A w))} = Set.univ := by
  apply Set.eq_univ_of_forall
  intro w
  change |1/(2*x) - gameValue (fun i j => (A i j:ℝ))| ≤ 1/(2*x)
  have halves : 1/x = 1/(2*x) + 1/(2*x) := by
    field_simp
    norm_num
  exact abs_le.mpr ⟨by linarith only [hv.2, halves], by linarith only [hv.1]⟩

theorem trivial_performance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} [NeZero n] {x : ℝ} (hx : 0<x)
    (A : MatrixInput n) (hv : gameValue (fun i j => (A i j:ℝ)) ∈ Set.Icc (0:ℝ) (1/x)) :
    Upper.SparseMatching.Performance μ ask 0 A 0
      {w | Good A (1/(2*x)) .value (out x w (observe ask 0 A w))} := by
  rw [all_tapes hx A hv]
  have hcost : (fun w : Ω => (queryCount (observe ask 0 A w):ℝ)) = fun _ => 0 := by
    funext w
    rw [(pathwise_zero A w).2,Nat.cast_zero]
  refine ⟨measurable_const, ?_, ?_, MeasurableSet.univ, ?_⟩
  · rw [hcost]
    exact integrable_const _
  · rw [hcost]
    simp
  · norm_num

/-- This existential has the quantifier order of the endpoint lower
bound: both algorithm components precede the promised matrix. -/
theorem trivial {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n : ℕ) [NeZero n] {x : ℝ} (hx : 0<x) :
    ∃ (rule : Ω → Rule (Cell n) ℚ) (estimate : Ω → Transcript (Cell n) ℚ → ℝ),
      ∀ A : MatrixInput n, Binary A →
        gameValue (fun i j => (A i j:ℝ)) ∈ Set.Icc (0:ℝ) (1/x) →
        Upper.SparseMatching.Performance μ rule 0 A 0
          {w | Good A (1/(2*x)) .value (estimate w (observe rule 0 A w))} :=
  ⟨ask, out x, fun A _ hv => trivial_performance μ hx A hv⟩

#print axioms all_tapes
#print axioms trivial
end
end Paper01.GapEndLowerTrivial
