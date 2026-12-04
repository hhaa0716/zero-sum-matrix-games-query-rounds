import GapThresholdGood
import GapThresholdTransfer
import GapExecCenterActual

namespace Paper01.GapThresholdProbability
noncomputable section
open Finset GapNoiseTree GapNoiseCoupled GapThresholdCoverTree
open FrontHistLocal FrontHistory GapExecProtocol Upper BinaryReduction.FrontTwoBatch
open scoped Classical
variable {n d l k : ℕ} [NeZero n]

def noiseSum (hk : 0<k) (A : Board n) (L : Solver n d l) (v e : ℝ)
    (h : List (Record n d l k)) : ℝ :=
  let hist := GapExecTree.restore (d:=d) (l:=l) hk A
  let law := GapExecTree.laws (GapExecCenter.rule e) L hk A v
  acc (fun r a => |GapNoise.score (GapExecCenter.treeX hist (v+e) (a::r)).val
    (rowError (mat A) law r a)|) h +
  acc (fun r a => |GapNoise.score (GapExecCenter.treeY hist (v-e) (a::r)).val
    (colError (mat A) law r a)|) h

def noiseCut (n k T : ℕ) (lam α : ℝ) : ℝ :=
  Real.log (n:ℝ) + Real.log (n:ℝ) + 2*(T:ℝ)*(lam^2/(8*k)+Real.log 2) +
    Real.log (1/α) + Real.log (1/α)

/-- A single-threshold leaf certificate under the actual distribution of
private histories. One-step first-pool covering and deterministic extraction
are the two interfaces provided by the geometric and execution modules. -/
theorem single (hk : 0<k) (A : Board n) (hA : ∀ i j, mat A i j ∈ Set.Icc (0:ℝ) 1)
    (L : Solver n d l) (v e : ℝ) (T : ℕ) (lam α dc : ℝ) (hla : 0 < lam) (hα : 0 < α)
    (C : List (Record n d l k) → Probe n d l → Prop)
    (cover : ∀ r, ∑ s, (GapExecTree.laws (GapExecCenter.rule e) L hk A v r).first s *
             miss (C r s) ≤ dc)
    (num : noiseCut n k T lam α ≤ lam*((T:ℝ)*e/4))
    (valid : ∀ r : List (Record n d l k), r.length = T →
      allGood (fun p a => C p a.1) r → noiseSum hk A L v e r ≤ (T:ℝ)*e/4 →
      FrontGrid.Good (mat A) v e (output (GapExecTree.restore hk A r) T v e)) :
    1 - ((T:ℝ)*dc + (α+α)) ≤ VaryingTree.probability
      (weight (GapExecCenter.rule e) L A v) (step hk A)
      (fun h => FrontGrid.Good (mat A) v e (output h T v e)) T 0 (empty n) := by
  classical
  let law := GapExecTree.laws (GapExecCenter.rule e) L hk A v
  let P := GapNoiseJoint.kernel k law
  rw [GapThresholdTransfer.history_probability]
  apply GapThresholdGood.acceptance P (fun r a => C r a.1) (noiseSum hk A L v e)
    _ T lam (noiseCut n k T lam α) ((T:ℝ)*e/4) dc (α+α) hla
  · intro r
    exact (first_marginal (law r) k (fun s => miss (C r s))).le.trans (cover r)
  · exact GapExecCenter.actual_noise hk A hA L v e T lam α hα
  · exact num
  · exact valid

#print axioms single
end
end Paper01.GapThresholdProbability
