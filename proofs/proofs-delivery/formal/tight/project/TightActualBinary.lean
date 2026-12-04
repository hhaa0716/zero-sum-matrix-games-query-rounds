import TightBinaryModel
import TightImplemented
import TightProbability

/-! End-to-end finite version of the speculative multiplicative-weights
valuation protocol. Two batches implement each block and the same algorithm
has a deterministic cap on every path and a per-input success guarantee. -/
namespace Paper01.TightActualBinary

open MeasureTheory Adaptive PathCollision ValueQueryModel BinaryReduction.WholeWindow
open scoped Classical
noncomputable section

theorem finite (n : ℕ) [NeZero n] (s η : ℝ) (hs : 0<s) (hs1 : s≤1) (hη : η=s/8)
    (B k d : ℕ) (hB : 0<B) (hk : 0<k) (hd : 0<d)
    (ht : 128*Real.log (6*(2*(n:ℝ))^2)/s^2 ≤ ((B*k:ℕ):ℝ))
    (hp : 2*((B*k:ℕ):ℝ)*(1-1/(1+η)^k)^d ≤ 1/12) :
    Available n s (2*B) (B*((k*d)^2+2*n*k)) := by
  have he : 0 ≤ η := by rw [hη]; positivity
  have hT := Nat.mul_pos hB hk
  let Tape := TightProbability.Tape (B*k) d
  let μ := TightProbability.outerLaw (B*k) d
  let win (b : TightMW.Board n) (u : Tape) := TightProbability.certified b s η he k d B u
  let K (u : Tape) := TightImplemented.kernel n η he k d (FrontPrivatePath.tapeAt u)
  let ask (u : Tape) := TightCross.rule (K u)
  let out (u : Tape) (tr : Transcript (Cell n) ℚ) :=
    (TightImplemented.report (TightCross.readout (K u) B tr)).1
  have cert (b : TightMW.Board n) :
      MeasurableSet {z | win b z} ∧ (2/3:ℝ) ≤ μ.real {z | win b z} :=
    TightProbability.actual_success b hs hs1 hη he hk B hT ht hp
  apply of_private_rule μ s (2*B) (B*((k*d)^2+2*n*k)) ask out win
    (fun b => (cert b).1) (fun b => (cert b).2)
  · intro A _ u
    have ha := TightImplemented.actual (fun p => A p.1 p.2) η he k d hd
      (FrontPrivatePath.tapeAt u) B
    simpa only [sq, observe, ask, K] using ha.2.1.trans (min_le_right _ _)
  · intro A hA u hu
    let tr := observe ask (2*B) A u
    let h := TightOuter.outer (bits A) η he k d (FrontPrivatePath.tapeAt u) B
    have board_eq : TightBlock.bitBoard (fun p => A p.1 p.2) = bits A := by
      funext i j
      by_cases hij : A i j = 1 <;> simp [TightBlock.bitBoard, bits, hij]
    have hread : TightCross.readout (K u) B tr = TightState.fromHist (bits A) h := by
      simpa only [tr, observe, ask, K, h, board_eq] using
        (TightImplemented.actual (fun p => A p.1 p.2) η he k d hd (FrontPrivatePath.tapeAt u) B).2.2
    change |(TightImplemented.report (TightCross.readout (K u) B tr)).1 -
      Upper.IntervalSolver.gameValue (fun i j => (A i j : ℝ))| ≤ s/2
    rw [hread, ← real_bits A hA]
    exact hu

#print axioms finite
end
end Paper01.TightActualBinary
