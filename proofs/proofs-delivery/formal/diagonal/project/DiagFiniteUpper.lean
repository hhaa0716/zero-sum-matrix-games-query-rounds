import DiagAlgorithm
import DiagCoarseStage
import DiagFine

/-! The two-stage estimator in the original paid-entry model. No strategy
information is assumed at the start of either stage. The interval center is
read solely from the first paid transcript. -/
namespace Paper01.DiagFiniteUpper
open MeasureTheory Adaptive PathCollision ValueQueryModel Upper.IntervalSolver
open BinaryReduction WholeWindow
noncomputable section

abbrev Tape (n : ℕ) := DiagCoarseStage.C n × DiagFine.Tape n

abbrev law (n : ℕ) [NeZero n] : Measure (Tape n) :=
  (DiagCoarseStage.law n).prod (DiagFine.law n)

/-- For all public dimensions with log n > 1, one protocol is fixed before
an arbitrary bounded rational or binary matrix is presented. -/
theorem finite_hard (D : InputClass) (n : ℕ) [NeZero n] (hL : 1 < DiagParams.L n) :
    DiagAlgorithm.HardAlgorithm (n:=n) (law n) D .value (DiagParams.s n)
      (DiagParams.rounds n) (DiagParams.paid n) := by
  let ready (A : MatrixInput n) (c : ℝ) :=
    |c - gameValue (fun i j => (A i j : ℝ))| ≤ DiagParams.coarse n / 2
  apply DiagAlgorithm.hard_algorithm (DiagCoarseStage.law n) (DiagFine.law n) D .value
    (DiagParams.s n) (CrossParameters.rounds (DiagParams.coarse n)) (2 * DiagParams.steps n)
    (CrossParameters.Q n (DiagParams.coarse n)) (DiagParams.finePaid n)
    (DiagCoarseStage.rule n hL) (DiagCoarseStage.out n hL)
    (DiagFine.rule n hL) (DiagFine.out n hL) ready
  · intro A ha
    exact (DiagCoarseStage.actual n hL A (allowed_bounded ha)).1
  · intro A ha
    exact (DiagCoarseStage.actual n hL A (allowed_bounded ha)).2
  · intro A ha c
    exact (DiagFine.bounds n hL c A (allowed_bounded ha)).1
  · intro A ha c
    exact (DiagFine.bounds n hL c A (allowed_bounded ha)).2.1
  · intro A ha c
    exact (DiagFine.bounds n hL c A (allowed_bounded ha)).2.2.1 (fun z =>
       |z - gameValue (fun i j => (A i j : ℝ))| ≤ DiagParams.s n / 2)
  · intro A ha c h
    exact (by norm_num : (5/6 : ℝ) ≤ 11/12).trans
      ((DiagFine.bounds n hL c A (allowed_bounded ha)).2.2.2 h)

theorem finite (D : InputClass) (n : ℕ) [NeZero n] (hL : 1 < DiagParams.L n) :
    HasAlgorithm (n:=n) (law n) D .value (DiagParams.s n)
      (DiagParams.rounds n) (DiagParams.paid n) :=
  (finite_hard D n hL).hasAlgorithm

#print axioms finite_hard
#print axioms finite
end
end Paper01.DiagFiniteUpper
