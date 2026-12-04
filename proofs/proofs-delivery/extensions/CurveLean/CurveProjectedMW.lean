import CurvePhaseCompiler
import CurveJointEvent

/-! A fixed tape implements binary multiplicative weights on a publicly
encoded virtual board, with all paid queries addressed to the physical board.
The joint success certificate controls the value and both projected candidates
through a single decoded virtual report. -/
namespace Paper01.CurveProjectedMW
open BinaryReduction.FrontTwoBatch Adaptive
noncomputable section
variable {n N : ℕ} [NeZero N]

def kernel (π : Fin N → Fin n) (encode : Fin N → Fin N → ℚ → ℚ)
    (η : ℝ) (he : 0 ≤ η) (k d : ℕ) (u : ℕ → TightPool.Seeds d × TightPool.Seeds d) :=
  CurvePhaseCompiler.project π encode (TightImplemented.kernel N η he k d u)

def bits (π : Fin N → Fin n) (encode : Fin N → Fin N → ℚ → ℚ)
    (A : Board n) : TightMW.Board N :=
  TightBlock.bitBoard (CurvePhaseCompiler.lift π encode A)

theorem actual (π : Fin N → Fin n) (encode : Fin N → Fin N → ℚ → ℚ)
    (A : Board n) (η : ℝ) (he : 0 ≤ η) (k d : ℕ) (hd : 0 < d)
    (u : ℕ → TightPool.Seeds d × TightPool.Seeds d) (B : ℕ) :
    let K := kernel π encode η he k d u
    let tr := run (TightCross.rule K) (fun _ => A) (2*B)
    let b := bits π encode A
    tr.length = 2*B ∧ queryCount tr ≤ min (n^2) (B*((k*d)^2+2*n*k)) ∧
      TightCross.readout K B tr = TightState.fromHist b (TightOuter.outer b η he k d u B) := by
  obtain ⟨rounds, paid, decoded⟩ := CurvePhaseCompiler.actual π encode
    (TightImplemented.kernel N η he k d u) A B
  exact ⟨rounds, by simpa only [sq, kernel] using paid,
    decoded.trans (TightImplemented.states_fromHist (CurvePhaseCompiler.lift π encode A) η he k d hd u B)⟩

theorem certified_report (π : Fin N → Fin n) (encode : Fin N → Fin N → ℚ → ℚ)
    (A : Board n) (s η : ℝ) (he : 0 ≤ η) (k d B : ℕ) (hd : 0 < d)
    (z : TightProbability.Tape (B*k) d)
    (hz : CurveJointEvent.certified (bits π encode A) s η he k d B z) :
    let K := kernel π encode η he k d (FrontPrivatePath.tapeAt z)
    let tr := run (TightCross.rule K) (fun _ => A) (2*B)
    let p := TightImplemented.report (TightCross.readout K B tr)
    let M := TightMWReadout.board (bits π encode A)
    |p.1 - Upper.IntervalSolver.gameValue M| ≤ s/2 ∧
      Upper.IntervalSolver.fullGap M p.2.1 p.2.2 ≤ s := by
  dsimp only
  rw [(actual π encode A η he k d hd (FrontPrivatePath.tapeAt z) B).2.2]
  exact hz

#print axioms actual
#print axioms certified_report
end
end Paper01.CurveProjectedMW
