import DiagAlgorithm
import CausalCompiler

/-! The one-batch branch for the accuracy range in which the classical
entry allowance already covers the complete payoff matrix. -/
namespace Paper01.TightFullTable
open MeasureTheory Adaptive PathCollision ValueQueryModel Upper
open Upper.IntervalSolver BinaryReduction.WholeWindow
noncomputable section

private def cells (n : ℕ) (_ : Cell n → ℚ) (_ : ℕ) : List (Cell n) :=
  Finset.univ.toList

private def value {n : ℕ} [NeZero n] (a : Cell n → ℚ) :=
  gameValue (fun i j => (a (i,j) : ℝ))

private theorem causal (n : ℕ) [NeZero n] :
    CausalCompiler.Causal (fun _ => True) (cells n) value 1 := by
  constructor
  · intros; rfl
  · intro a b _ _ h
    have eq : a = b := by
      funext p
      exact h 0 (by decide) p (by simp [cells])
    rw [eq]

/-- Private random space with one tape. Every cell is queried exactly once. -/
theorem exact_value (n : ℕ) [NeZero n] (D : InputClass) (s : ℝ) (hs : 0 ≤ s) :
    DiagAlgorithm.HardAlgorithm (n:=n) (Measure.dirac ()) D .value s 1 (n^2) := by
  let ask : Unit → Rule (Cell n) ℚ :=
    fun _ => CausalCompiler.queryRule (fun _ => True) (cells n)
  let out : Unit → Transcript (Cell n) ℚ → ℝ :=
    fun _ => CausalCompiler.readOutput 0 (fun _ => True) (cells n) value 1
  refine ⟨ask,out,?_⟩
  intro A _
  let board : Cell n → ℚ := fun p => A p.1 p.2
  have cost (w : Unit) : queryCount (observe ask 1 A w) ≤ n^2 := by
    change queryCount (run (CausalCompiler.queryRule _ _) (fun _ => board) 1) ≤ _
    rw [CausalCompiler.compiled_cost (causal n) board trivial]
    simp [cells, pow_two]
  have ok (w : Unit) : Good A s .value (out w (observe ask 1 A w)) := by
    change |CausalCompiler.readOutput _ _ _ _ _ (run _ (fun _ => board) 1) - value board| ≤ s/2
    rw [CausalCompiler.compiled_output (causal n) board trivial (0:ℝ)]
    simp only [sub_self, abs_zero]
    linarith
  refine ⟨cost, BinaryReduction.CrossOriginalModel.performance_of_pathwise _ ask 1 A (n^2) _ cost ?_⟩
  have all : {w | Good A s .value (out w (observe ask 1 A w))} = Set.univ :=
    Set.eq_univ_of_forall ok
  rw [all]
  norm_num [Measure.real]

#print axioms exact_value
end
end Paper01.TightFullTable
