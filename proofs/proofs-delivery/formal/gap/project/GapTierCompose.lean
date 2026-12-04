import GapTierWindow
import GapTierTrial
import GapTightPilotDefs
import DiagAlgorithm

/-! Independent coarse and fine tapes are combined into a single actual
rule in the original entry-query model. The algorithm can use a different
fine window for every coarse transcript, including inaccurate transcripts. -/
namespace Paper01.GapTierCompose
open MeasureTheory Adaptive ValueQueryModel PathCollision Upper.IntervalSolver
open BinaryReduction.WholeWindow GapTierPilotScale GapTierCost GapTierTrial
noncomputable section

theorem finite {n R Q : ℕ} {eps K : ℝ} [NeZero n]
    (widthOK : WidthFacts n K) (hx : 0 < x n) (P : GapTightPilot.Pilot n (width n) R Q)
    (S : Scheme n eps K) (trials : Reliable S) :
    DiagAlgorithm.HardAlgorithm (n:=n) (P.μ.prod (GapTierWindow.law S.horizon))
      .binary .value (1 / x n) (R + 2*S.horizon) (Q + FineCost S) := by
  let ready (A : MatrixInput n) (c : ℝ) := |c - gameValue (fun i j => (A i j : ℝ))| ≤ width n / 2
  have he : 0 ≤ GapTierTrial.error n := by unfold GapTierTrial.error; positivity
  have fine (A : MatrixInput n) (ha : Allowed .binary A) (c : ℝ) :=
    GapTierWindow.bounds S.centers S.solver S.cut_pos (mesh n) S.horizon (width n) c
      (GapTierTrial.error n) (1/x n) A ha widthOK.mesh_pos he widthOK.precision (trials A ha)
  apply DiagAlgorithm.hard_algorithm P.μ (GapTierWindow.law S.horizon) .binary .value
    (1 / x n) R (2*S.horizon) Q (FineCost S) P.ask P.out
    (GapTierWindow.rule S.centers S.solver S.cut_pos (mesh n) S.horizon (width n))
    (fun c => GapTierWindow.out S.centers S.solver S.cut_pos (mesh n) S.horizon (width n) c (GapTierTrial.error n))
    ready
  · exact P.cap
  · exact P.success
  · exact fun A ha c => (fine A ha c).1
  · exact fun A ha c => (fine A ha c).2.1
  · exact fun A ha c => (fine A ha c).2.2.1 _
  · exact fun A ha c h => (by norm_num : (5/6:ℝ) ≤ 11/12).trans ((fine A ha c).2.2.2 h)

#print axioms finite
end
end Paper01.GapTierCompose
