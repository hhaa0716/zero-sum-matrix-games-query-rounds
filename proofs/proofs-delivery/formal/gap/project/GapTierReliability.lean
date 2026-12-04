import GapTierFirst
import GapThresholdOne

/-! Apply the conditional sampling estimate at the actual entropy centres
on each realised history. All remaining quantities are public functions
of the dimension and the fixed budget slack. -/
namespace Paper01.GapTierReliability
open Finset BinaryReduction BinaryReduction.WholeWindow Upper.IntervalSolver
open GapExecProtocol GapExecCenter GapTierPhysical GapTierFirst
open GapTierCost GapTierParams
noncomputable section

theorem reliable {n : ℕ} [NeZero n] {eps K : ℝ} (p : Numbers eps K n)
    (first : FirstBound p) : GapTierTrial.Reliable (scheme p) := by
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

#print axioms reliable
end
end Paper01.GapTierReliability
