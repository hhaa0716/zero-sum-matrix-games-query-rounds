import CurveRationalModel
import CurveProjectedMW

/-! An implementation lemma for a public encoding of the physical matrix.
The two decoded strategies must satisfy the stated numerical transfer
implication for this same virtual report. -/
namespace Paper01.CurveRational
open MeasureTheory Adaptive PathCollision ValueQueryModel BinaryReduction.WholeWindow
noncomputable section
variable {n N : ℕ} [NeZero n] [NeZero N]

abbrev Report (m : ℕ) := ℝ × (TightPool.Dist m × TightPool.Dist m)

def matrixBits (π : Fin N → Fin n) (encode : Fin N → Fin N → ℚ → ℚ)
    (A : MatrixInput n) := CurveProjectedMW.bits π encode (fun p => A p.1 p.2)

theorem finite (π : Fin N → Fin n) (encode : Fin N → Fin N → ℚ → ℚ)
    (decode : Report N → Output .both n) (s τ : ℝ) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (B k d : ℕ) (hB : 0 < B) (hk : 0 < k) (hd : 0 < d)
    (ht : 128*Real.log (6*(2*(N:ℝ))^2)/τ^2 ≤ ((B*k:ℕ):ℝ))
    (hp : 2*((B*k:ℕ):ℝ)*(1-1/(1+τ/8)^k)^d ≤ 1/12)
    (transfer : ∀ A : MatrixInput n, Allowed .rational A → ∀ p : Report N,
      let M := TightMWReadout.board (matrixBits π encode A)
      |p.1 - Upper.IntervalSolver.gameValue M| ≤ τ/2 →
      Upper.IntervalSolver.fullGap M p.2.1 p.2.2 ≤ τ → Good A s .both (decode p)) :
    Available n s (2*B) (min (n^2) (B*((k*d)^2+2*n*k))) := by
  have he : 0 ≤ τ/8 := by positivity
  let μ := TightProbability.outerLaw (B*k) d
  let K (z : TightProbability.Tape (B*k) d) :=
    CurveProjectedMW.kernel π encode (τ/8) he k d (FrontPrivatePath.tapeAt z)
  let ask (z : TightProbability.Tape (B*k) d) := TightCross.rule (K z)
  let out (z : TightProbability.Tape (B*k) d) (tr : Transcript (Cell n) ℚ) :=
    decode (TightImplemented.report (TightCross.readout (K z) B tr))
  let win (b : TightMW.Board N) (z : TightProbability.Tape (B*k) d) :=
    CurveJointEvent.certified b τ (τ/8) he k d B z
  have cert (b : TightMW.Board N) :
      MeasurableSet {z | win b z} ∧ (2/3:ℝ) ≤ μ.real {z | win b z} :=
    CurveJointEvent.actual_success b hτ hτ1 rfl he hk B (Nat.mul_pos hB hk) ht hp
  apply of_virtual μ s _ _ ask out (matrixBits π encode) win
    (fun b => (cert b).1) (fun b => (cert b).2)
  · intro A _ z
    exact (CurveProjectedMW.actual π encode (fun p => A p.1 p.2) (τ/8) he k d hd
      (FrontPrivatePath.tapeAt z) B).2.1
  · intro A hA z hz
    have joint := CurveProjectedMW.certified_report π encode (fun p => A p.1 p.2)
      τ (τ/8) he k d B hd z hz
    exact transfer A hA _ joint.1 joint.2

#print axioms finite
end
end Paper01.CurveRational
