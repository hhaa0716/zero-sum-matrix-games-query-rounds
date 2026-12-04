import GapTierReliability
import GapTierFirstUse

/-! The multiscale uniform sampling and conditional concentration arguments
use only the entry bounds. The scheme and its finite history law are the same
for every bounded rational matrix, including mixed nonbinary payoffs. -/
namespace Paper01.CurveFineReliable
open Finset BinaryReduction BinaryReduction.WholeWindow Upper.IntervalSolver
open GapExecProtocol GapExecCenter GapTierPhysical GapTierFirst
open GapTierCost GapTierParams
noncomputable section

def Reliable {n : ℕ} {eps K : ℝ} [NeZero n] (S : GapTierTrial.Scheme n eps K) : Prop :=
  ∀ A : ValueQueryModel.MatrixInput n, Allowed .rational A → ∀ v : ℝ,
    1 - 1 / (12 * ((GapTierPilotScale.mesh n : ℝ) + 1)) ≤
      Upper.VaryingTree.probability
        (weight S.centers S.solver (fun ij => A ij.1 ij.2) v)
        (step S.cut_pos (fun ij => A ij.1 ij.2))
        (fun h => FrontGrid.Good (fun i j => (A i j : ℝ)) v (GapTierTrial.error n)
          (FrontHistory.output h S.horizon v (GapTierTrial.error n))) S.horizon 0 (FrontHistory.empty n)

theorem reliable {n : ℕ} [NeZero n] {eps K : ℝ} (p : Numbers eps K n)
    (first : FirstBound p) : Reliable (scheme p) := by
  intro A hA v
  let board : FrontTwoBatch.Board n := fun t => A t.1 t.2
  have unit (i j : Fin n) : FrontHistLocal.mat board i j ∈ Set.Icc (0:ℝ) 1 := by
    obtain ⟨hl,hu⟩ := allowed_bounded hA i j
    change 0 ≤ (A i j : ℝ) ∧ (A i j : ℝ) ≤ 1
    exact ⟨by exact_mod_cast hl,by exact_mod_cast hu⟩
  let hist := GapExecTree.restore (d:=ds eps K n 0) (l:=GapExecLayout.total (sizes eps K n))
    p.line_pos board
  let event r := represented p board unit (treeX hist (v+GapTierParams.error n) r) (treeY hist (v-GapTierParams.error n) r)
  have prior (r) : (∑ z, (GapExecTree.laws (rule (GapTierParams.error n))
      (GapExecSolver.strategies (assignment eps K n) (tail eps n) (p.sizes_pos 0)
        (tails_nonneg p)) p.line_pos board v r).first z *
      GapThresholdCoverTree.miss (event r z)) ≤ 2*(D eps n:ℝ)*alpha n :=
    first board unit (treeX hist (v+GapTierParams.error n) r) (treeY hist (v-GapTierParams.error n) r)
  have hxp : 0 < x n := by linarith [p.x_one]
  have hbp : 0 < B eps n := by linarith [p.B_one]
  have hep : 0 < GapTierParams.error n := by unfold GapTierParams.error; positivity
  have hlp : 0 < GapTierParams.weight eps n := by unfold GapTierParams.weight; positivity
  have conf := GapThresholdOne.single (assignment eps K n) (tail eps n) (p.sizes_pos 0)
    (tails_nonneg p) p.line_pos board unit v (GapTierParams.error n) (delta n) (B eps n)
    hbp hep p.margin (level eps n) (fun j => scale_lower p j.val) (steps K n)
    p.duration_pos p.duration_cost (GapTierParams.weight eps n) (alpha n) (2*(D eps n:ℝ)*alpha n)
    hlp (Real.exp_pos _) (by
      unfold GapThresholdProbability.noiseCut
      have estimate := p.noise
      unfold GapTierCost.x at estimate
      linarith only [estimate]) event prior (fun r a good =>
      good (treeX hist (v+GapTierParams.error n) (a::r)) (treeY hist (v-GapTierParams.error n) (a::r)))
  refine le_trans ?_ conf
  linarith only [p.total_failure]

theorem actual {n : ℕ} [NeZero n] {eps K : ℝ} (p : Numbers eps K n) :
    Reliable (scheme p) := reliable p (GapTierFirstUse.first_bound p)

#print axioms actual
end
end Paper01.CurveFineReliable
