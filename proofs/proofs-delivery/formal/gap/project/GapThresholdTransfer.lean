import GapExecTree

namespace Paper01.GapThresholdTransfer
noncomputable section
open MeasureTheory FrontHistLocal FrontHistory GapExecProtocol Upper
open BinaryReduction.FrontTwoBatch
variable {n d l k : ℕ} [NeZero n]

/-- The history-only acceptance probability in the paper's algorithm is
exactly the probability of the same acceptance event on full sample leaves. -/
theorem history_probability (C : Centers n) (L : Solver n d l) (hk : 0<k) (A : Board n)
    (v : ℝ) (T : ℕ) (G : Hist n → Prop) :
    VaryingTree.probability (weight C L A v) (step hk A) G T 0 (empty n) =
      GapNoiseTree.mean (GapNoiseJoint.kernel k (GapExecTree.laws C L hk A v))
        (fun r => @ite ℝ (G (GapExecTree.restore hk A r)) (Classical.propDecidable _) 1 0) T [] := by
  classical
  have hh := (GapExecProtocol.event_law C L hk A v T G).2
  have rr := (GapExecTree.event_law C L hk A v T (fun r => G (GapExecTree.restore hk A r))).2
  simp only [GapExecTree.restore_path] at rr
  exact hh.symm.trans rr

#print axioms history_probability
end
end Paper01.GapThresholdTransfer
