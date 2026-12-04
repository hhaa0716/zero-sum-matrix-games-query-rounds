import CurveJointModel

/-! The complete-read branch returns a single exact saddle and its value. -/
namespace Paper01.CurveJoint
open MeasureTheory Adaptive PathCollision ValueQueryModel Upper Upper.IntervalSolver
open BinaryReduction.WholeWindow
noncomputable section

private def fullCells (n : ℕ) (_ : Cell n → ℚ) (_ : ℕ) : List (Cell n) :=
  Finset.univ.toList

private def raw {n : ℕ} (a : Cell n → ℚ) : Fin n → Fin n → ℝ :=
  fun i j => a (i,j)

private def exactOut {n : ℕ} [NeZero n] (a : Cell n → ℚ) : Output .both n :=
  let h := ZeroError.exact_pair (raw a)
  (gameValue (raw a), OutputMatch.lowerModelStrategy (Classical.choose h),
    OutputMatch.lowerModelStrategy (Classical.choose (Classical.choose_spec h)))

private theorem exact_causal (n : ℕ) [NeZero n] :
    CausalCompiler.Causal (fun _ => True) (fullCells n) exactOut 1 := by
  constructor
  · intros; rfl
  · intro a b _ _ h
    have eq : a = b := by
      funext p
      exact h 0 (by decide) p (by simp [fullCells])
    rw [eq]

theorem full_table (n : ℕ) [NeZero n] (D : InputClass) (s : ℝ) (hs : 0 ≤ s) :
    DiagAlgorithm.HardAlgorithm (n:=n) (Measure.dirac ()) D .both s 1 (n^2) := by
  let ask : Unit → Rule (Cell n) ℚ :=
    fun _ => CausalCompiler.queryRule (fun _ => True) (fullCells n)
  let zero : Output .both n := exactOut (fun _ => 0)
  let out : Unit → Transcript (Cell n) ℚ → Output .both n :=
    fun _ => CausalCompiler.readOutput zero (fun _ => True) (fullCells n) exactOut 1
  refine ⟨ask,out,?_⟩
  intro A _
  let a : Cell n → ℚ := fun p => A p.1 p.2
  have cost (w : Unit) : queryCount (observe ask 1 A w) ≤ n^2 := by
    change queryCount (run (CausalCompiler.queryRule _ _) (fun _ => a) 1) ≤ _
    rw [CausalCompiler.compiled_cost (exact_causal n) a trivial]
    simp [fullCells, pow_two]
  have ok (w : Unit) : Good A s .both (out w (observe ask 1 A w)) := by
    change Good A s .both (CausalCompiler.readOutput _ _ _ _ _ (run _ (fun _ => a) 1))
    rw [CausalCompiler.compiled_output (exact_causal n) a trivial zero]
    constructor
    · change |gameValue (raw a) - gameValue (raw a)| ≤ s/2
      simp only [sub_self, abs_zero]
      linarith
    · exact (Classical.choose_spec (Classical.choose_spec (ZeroError.exact_pair (raw a)))).trans hs
  refine ⟨cost, BinaryReduction.CrossOriginalModel.performance_of_pathwise _ ask 1 A (n^2) _ cost ?_⟩
  have all : {w | Good A s .both (out w (observe ask 1 A w))} = Set.univ :=
    Set.eq_univ_of_forall ok
  rw [all]
  norm_num [Measure.real]

#print axioms full_table
end
end Paper01.CurveJoint
