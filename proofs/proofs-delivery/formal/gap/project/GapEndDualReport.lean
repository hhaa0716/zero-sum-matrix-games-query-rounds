import GapEndDualPaid
import GapEndPick
import GapEndSymmetry

/-! The public decoder picks the narrower valid certificate from the two
endpoint simulations. It never consults the input to make this choice. -/
namespace Paper01.GapEndDualReport
open BinaryReduction.FrontTwoBatch GapEndImplemented GapEndUniform GapEndDualPaid
open Upper.IntervalSolver
noncomputable section
variable {n B : ℕ} [NeZero n]

def answer (H B m T : ℕ) (t : ℝ) (u : Fin H → Fin B → Raw)
    (tr : Adaptive.Transcript (Cell n) ℚ) :=
  let pq := readout H B m T t u tr
  GapEndPick.narrower pq.1 (GapEndSymmetry.swapState pq.2)

omit [NeZero n] in
theorem high_eq (A : Board n) :
    GapEndRead.trans (raw (GapEndDual.high A)) = GapEndSymmetry.dual (raw A) := by
  funext i j
  simp [GapEndRead.trans,raw,GapEndDual.high,GapEndSymmetry.dual]

theorem both_valid (A : Board n) (hA : ∀ i j, raw A i j ∈ Set.Icc (0:ℝ) 1)
    (g k : GapEnd.Hist n) :
    sound (raw A) (GapEndObservable.report (truth (GapEndDual.low A) g)) ∧
    sound (raw A) (GapEndSymmetry.swapState
      (GapEndObservable.report (truth (GapEndDual.high A) k))) := by
  constructor
  · exact GapEndObservable.valid _ _ (fun i j => hA j i)
  · apply GapEndSymmetry.sound_from_dual
    rw [← high_eq A]
    apply GapEndObservable.valid
    intro i j
    have h := GapEndSymmetry.dual_bounded hA j i
    change GapEndSymmetry.dual (raw A) j i ∈ _ at h
    rw [← high_eq A] at h
    exact h

theorem chosen (A : Board n) (hA : ∀ i j, raw A i j ∈ Set.Icc (0:ℝ) 1)
    (t : ℝ) (T m H : ℕ) (u : Fin H → Fin B → Raw) :
    let tr := Adaptive.run (ask (policy n H B m T t u)) (fun _ => A) (2*H)
    let out := answer H B m T t u tr
    let pq := readout H B m T t u tr
    sound (raw A) out ∧ width out = min (width pq.1) (width pq.2) := by
  dsimp only
  unfold answer
  rw [outputs]
  have hv := both_valid A hA (history (GapEndDual.low A) t T m H u)
    (history (GapEndDual.high A) t T m H u)
  exact ⟨GapEndPick.valid hv.1 hv.2, (GapEndPick.size _ _).trans
    (congrArg (min _) (GapEndSymmetry.width_swap _))⟩

#print axioms chosen
end
end Paper01.GapEndDualReport


