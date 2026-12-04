import GapTierPhysical
import GapExecCenterCut
import GapThresholdCoverTree

/-! Explicit one-step event joining the pool coverage proof to the real
random history. This predicate must hold for every pair of posterior
distributions with sufficiently small tails, including data-selected pairs. -/
namespace Paper01.GapTierFirst
open Finset Upper.IntervalSolver BinaryReduction.FrontTwoBatch FrontHistLocal
open GapTierPhysical GapExecCenter GapTierParams
noncomputable section
variable {n : ℕ} [NeZero n] {eps K : ℝ}

abbrev sizes (eps K : ℝ) (n : ℕ) (i : Fin (H eps n)) := ds eps K n (i.val+1)
abbrev assignment (eps K : ℝ) (n : ℕ) := GapExecLayout.tier (sizes eps K n)
abbrev Pool (eps K : ℝ) (n : ℕ) :=
  Probe n (ds eps K n 0) (GapExecLayout.total (sizes eps K n))

def represented (p : Numbers eps K n) (A : Board n)
    (unit : ∀ i j, mat A i j ∈ Set.Icc (0:ℝ) 1)
    (P Q : Mix (Fin n)) (z : Pool eps K n) : Prop :=
  ∀ P' Q' : Mix (Fin n),
    (∀ j, excess P P' (level eps n j) ≤ tail eps n j) →
    (∀ j, excess Q Q' (level eps n j) ≤ tail eps n j) →
    GapCut.Represents
      (GapExecSolver.stage (assignment eps K n) (tail eps n) (p.sizes_pos 0)
        (tails_nonneg p) z A unit) P'.val Q'.val (delta n)

def FirstBound (p : Numbers eps K n) : Prop :=
  ∀ (A : Board n) (unit : ∀ i j, mat A i j ∈ Set.Icc (0:ℝ) 1) (P Q : Mix (Fin n)),
    (∑ z : Pool eps K n, GapExecDraw.probeWeight P Q z *
      GapThresholdCoverTree.miss (represented p A unit P Q z)) ≤ 2*(D eps n : ℝ)*alpha n

end
end Paper01.GapTierFirst
