import GapExecCenterTree
import GapExecTree

/-! The coupled empirical noise theorem for the actual first-batch probes and
second-batch row/column draws; both posterior strategies see the full record. -/
noncomputable section
open scoped BigOperators Classical
namespace Paper01.GapExecCenter
open BinaryReduction.FrontTwoBatch FrontHistory FrontHistLocal GapExecProtocol
open Upper Upper.IntervalSolver GapNoiseTree GapNoiseCoupled
variable {n d l k : ℕ} [NeZero n]

def rule (e : ℝ) : GapExecProtocol.Centers n :=
  fun t v h => (xCenter h t (v+e), yCenter h t (v-e))

theorem restore_prefix (hk : 0<k) (A : Board n) (r : List (Record n d l k)) (a : Record n d l k) :
    Prefix r.length (GapExecTree.restore hk A r) (GapExecTree.restore hk A (a::r)) :=
  put_prefix r.length (GapExecTree.restore hk A r)
    (Upper.ZeroError.empiricalMix hk a.2.1) (Upper.ZeroError.empiricalMix hk a.2.2)
    (rowScores (⟨a.2.1,a.2.2⟩ : Emp n k) A) (colScores (⟨a.2.1,a.2.2⟩ : Emp n k) A)

theorem restore_observed (hk : 0<k) (A : Board n) (r : List (Record n d l k)) :
    Observed (mat A) (GapExecTree.restore hk A r) r.length := by
  induction r with
  | nil => exact fun _ ht => (Nat.not_lt_zero _ ht).elim
  | cons a r ih =>
    let P : FrontHistPolicy.Params 1 k := ⟨0,0,0,by decide,hk,le_rfl,le_rfl⟩
    exact FrontHistPolicy.observed_record P r.length A (GapExecTree.restore hk A r)
      ⟨a.2.1,a.2.2⟩ ih

def actualX (hk : 0<k) (A : Board n) (v e : ℝ) (T : ℕ) :=
  noisyX (β:=Record n d l k) (GapExecTree.restore hk A) (restore_prefix hk A) (v+e) (v-e) T

def actualY (hk : 0<k) (A : Board n) (v e : ℝ) (T : ℕ) :=
  noisyY (β:=Record n d l k) (GapExecTree.restore hk A) (restore_prefix hk A) (v+e) (v-e) T

theorem actual_noise (hk : 0<k) (A : Board n) (hA : ∀ i j, mat A i j ∈ Set.Icc (0:ℝ) 1)
    (L : Solver n d l) (v e : ℝ) (T : ℕ) (lam α : ℝ) (hα : 0<α) :
    let hist := GapExecTree.restore (d:=d) (l:=l) hk A
    let law := GapExecTree.laws (rule e) L hk A v
    let qx (r : List (Record n d l k)) (a : Record n d l k) := (treeX hist (v+e) (a::r)).val
    let qy (r : List (Record n d l k)) (a : Record n d l k) := (treeY hist (v-e) (a::r)).val
    GapNoiseTree.mean (GapNoiseJoint.kernel k law) (fun h =>
      if Real.log (n:ℝ) + Real.log (n:ℝ) + 2*(T:ℝ)*(lam^2/(8*k) + Real.log 2) +
        Real.log (1/α) + Real.log (1/α) ≤ lam * (
        acc (fun r a => |GapNoise.score (qx r a) (rowError (mat A) law r a)|) h +
        acc (fun r a => |GapNoise.score (qy r a) (colError (mat A) law r a)|) h) then 1 else 0)
      T [] ≤ α+α := by
  exact coupled_sum hk (mat A) hA (GapExecTree.laws (rule e) L hk A v)
    (actualX hk A v e T) (actualY hk A v e T) lam α α hα hα

#print axioms actual_noise
end Paper01.GapExecCenter
