import FrontUpperBridge
import ZeroError
import DegreeTwoExecutor

/-! At quadratic budget the complete payoff table is available after one
batch. Exact minimax computation on the transcript is free in the model. -/
namespace Paper01.FrontQuadraticRead
open BinaryReduction WholeWindow MeasureTheory Adaptive PathCollision ValueQueryModel
open Upper Upper.IntervalSolver
noncomputable section

private def ask {n : ℕ} (_ : Unit) : Rule (Cell n) ℚ := fun _ _ => Finset.univ.toList

private def table {n : ℕ} (tr : Transcript (Cell n) ℚ) : MatrixInput n :=
  fun i j => DegreeTwoExecutor.decode (tr.headD []) (i,j)

private theorem table_exact {n : ℕ} (A : MatrixInput n) (w : Unit) :
    table (observe ask 1 A w) = A := by
  funext i j
  exact (DegreeTwoExecutor.decode_observed (fun q : Cell n => A q.1 q.2)
    Finset.univ (i,j) (Finset.mem_univ _)).symm

theorem count {n : ℕ} (A : MatrixInput n) (w : Unit) :
    queryCount (observe ask 1 A w) = n^2 := by
  simp [observe,Adaptive.run,queryCount,ask,pow_two,Fintype.card_prod]

theorem algorithm (n : ℕ) [NeZero n] (D : InputClass) (t : Task) (s : ℝ) (hs : 0≤s) :
    HasAlgorithm (n:=n) (Measure.dirac ()) D t s 1 ((n:ℝ)^2) := by
  let report (A : MatrixInput n) := ZeroError.verify (fun i j => (A i j : ℝ)) s none
  let out (_ : Unit) (tr : Transcript (Cell n) ℚ) := FrontUpperBridge.readTask t (report (table tr))
  refine ⟨ask, out, ?_⟩
  intro A _
  let win := {w : Unit | Good A s t (out w (observe ask 1 A w))}
  have succ : win = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro w
    change Good A s t (FrontUpperBridge.readTask t (report (table (observe ask 1 A w))))
    rw [table_exact]
    have ok := ZeroError.verify_always_correct (fun i j => (A i j : ℝ)) s hs none
    cases t with
    | value => exact ok.2
    | gap => exact ok.1
    | both => exact ⟨ok.2,ok.1⟩
  have prob : (2/3:ℝ) ≤ (Measure.dirac ()).real win := by rw [succ]; norm_num [Measure.real]
  simpa only [Nat.cast_pow] using CrossOriginalModel.performance_of_pathwise (Measure.dirac ())
    ask 1 A (n^2) win (fun w => (count A w).le) prob

#print axioms algorithm
end
end Paper01.FrontQuadraticRead
