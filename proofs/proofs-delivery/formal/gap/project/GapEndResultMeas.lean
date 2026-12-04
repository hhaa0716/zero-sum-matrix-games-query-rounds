import GapEndHistoryMeas
import GapEndResult

/-! Exact measurability of a transcript-decoded output. The low and high
endpoint simulations use the same tape; their histories take countably
many possible values. -/
namespace Paper01.GapEndResult
open MeasureTheory GapEndLaw GapEndRates GapEndUniform Upper.IntervalSolver
open BinaryReduction.FrontTwoBatch GapEndImplemented GapEndHistoryMeas
open scoped Classical
noncomputable section
variable {n : ℕ} [NeZero n]

theorem output_meas (A : Board n) (d : ℝ) (P : Upper.IntervalSolver.State (Fin n) (Fin n) → Prop) :
    MeasurableSet {u : Tape n d | P (decoder n u (record A u))} := by
  let D := GapEndDual.low A
  let F := GapEndDual.high A
  let choose := fun h k : GapEnd.Hist n => GapEndPick.narrower
    (GapEndObservable.report (truth D h)) (GapEndSymmetry.swapState (GapEndObservable.report (truth F k)))
  have eqn (u : Tape n d) : decoder n u (record A u) =
      choose (hist (raw D) d u) (hist (raw F) d u) := by
    exact congrArg (fun p : Upper.IntervalSolver.State (Fin n) (Fin n) ×
        Upper.IntervalSolver.State (Fin n) (Fin n) => GapEndPick.narrower p.1 (GapEndSymmetry.swapState p.2))
      (GapEndDualPaid.outputs A (t d) (steps (Real.log n) d) (block (Real.log n)) (phases (Real.log n) d) u)
  simp only [eqn]
  apply bind_event (fun u : Tape n d => hist (raw D) d u)
    (fun h u => P (choose h (hist (raw F) d u)))
  · intro h
    exact GapEndHistoryMeas.many (raw D) _ _ _ _ _ [] (· = h)
  · intro h
    exact GapEndHistoryMeas.many (raw F) _ _ _ _ _ [] (fun k => P (choose h k))

theorem joint_meas (A : Board n) {d : ℝ} :
    MeasurableSet {u : Tape n d | let out := decoder n u (record A u)
      fullGap (raw A) out.row out.col ≤ 1/Real.log n ∧
        |midpoint out-gameValue (raw A)| ≤ (1/Real.log n)/2} :=
  output_meas A d (fun out => fullGap (raw A) out.row out.col ≤ 1/Real.log n ∧
    |midpoint out-gameValue (raw A)| ≤ (1/Real.log n)/2)

theorem successExactAt (A : Board n) (hA : ∀ i j, raw A i j ∈ Set.Icc (0:ℝ) 1) {d : ℝ}
    (hx : 200000 ≤ Real.log n) (hy : 1 ≤ Real.log (Real.log n))
    (d1 : 1 ≤ d) (dmax : d ≤ radius n)
    (hv : min (gameValue (raw A)) (1-gameValue (raw A)) ≤ d/Real.log n) :
    let S := {u : Tape n d | let out := decoder n u (record A u)
      fullGap (raw A) out.row out.col ≤ 1/Real.log n ∧
        |midpoint out-gameValue (raw A)| ≤ (1/Real.log n)/2}
    MeasurableSet S ∧ 5/6 ≤ (law n d).real S := by
  dsimp only
  obtain ⟨E,_,p,he⟩ := successAt A hA hx hy d1 dmax hv
  let _ : IsProbabilityMeasure (law n d) := by unfold law; infer_instance
  exact ⟨joint_meas A,p.trans (measureReal_mono he)⟩

#print axioms output_meas
#print axioms successExactAt
end
end Paper01.GapEndResult
