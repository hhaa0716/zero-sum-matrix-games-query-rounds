import GapThresholdPay
import GapExecTree
import GapExecSolver

namespace Paper01.GapThresholdNoise
noncomputable section
open FrontHistLocal Upper.ZeroError BinaryReduction.FrontTwoBatch GapExecProtocol GapExecSolver
variable {n d l H k : ℕ} [NeZero n]

theorem edge (C : Centers n) (tier : Fin l → Fin H) (b : Fin (H+1) → ℝ)
    (hd : 0<d) (hb : ∀ j, 0≤b j) (hk : 0<k) (A : Board n)
    (unit : ∀ i j, mat A i j ∈ Set.Icc 0 1) (v : ℝ)
    (r : List (Record n d l k)) (a : Record n d l k) (u z : Fin n → ℝ) :
    let S := stage tier b hd hb a.1 A unit
    let law := GapExecTree.laws C (GapExecSolver.strategies tier b hd hb) hk A v
    GapCut.noise S u (empiricalMix hk a.2.1).val z (empiricalMix hk a.2.2).val =
      |GapNoise.score u (GapNoiseCoupled.rowError (mat A) law r a)| +
      |GapNoise.score z (GapNoiseCoupled.colError (mat A) law r a)| := by
  exact GapThresholdPay.edge _ hk _ r a (stage_moves tier b hd hb a.1 A unit).1
    (stage_moves tier b hd hb a.1 A unit).2 u z

#print axioms edge
end
end Paper01.GapThresholdNoise
