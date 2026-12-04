import GapExecProtocol
import GapTierPilotScale
import FrontGrid

/-! The interface from the single-threshold analysis to the implemented
parallel solver. In particular its success predicate is an event of the
specific private history law; it is not an independent confidence oracle. -/
namespace Paper01.GapTierTrial
open BinaryReduction BinaryReduction.WholeWindow Upper.IntervalSolver
open GapTierCost GapExecProtocol
noncomputable section

abbrev error (n : ℕ) : ℝ := 1 / x n / 4

structure Scheme (n : ℕ) (eps K : ℝ) [NeZero n] where
  smallCount : ℕ
  extraCount : ℕ
  cutCount : ℕ
  horizon : ℕ
  centers : Centers n
  solver : Solver n smallCount extraCount
  cut_pos : 0 < cutCount
  small_bound : smallCount ≤ small eps K n
  extra_bound : extraCount ≤ layers K n * large K n
  cut_bound : cutCount ≤ cut K n
  horizon_bound : horizon ≤ steps K n

def Reliable {n : ℕ} {eps K : ℝ} [NeZero n] (S : Scheme n eps K) : Prop :=
  ∀ A : Paper01.ValueQueryModel.MatrixInput n, Allowed .binary A → ∀ v : ℝ,
    1 - 1 / (12 * ((GapTierPilotScale.mesh n : ℝ) + 1)) ≤
      Upper.VaryingTree.probability
        (weight S.centers S.solver (fun p => A p.1 p.2) v)
        (step S.cut_pos (fun p => A p.1 p.2))
        (fun h => FrontGrid.Good (fun i j => (A i j : ℝ)) v (error n)
          (FrontHistory.output h S.horizon v (error n))) S.horizon 0 (FrontHistory.empty n)

abbrev FineCost {n : ℕ} {eps K : ℝ} [NeZero n] (S : Scheme n eps K) :=
  FrontTwoBatch.budget n (GapTierPilotScale.mesh n + 1) S.smallCount S.extraCount
    S.cutCount S.horizon

theorem raw_cap {n R Q : ℕ} {eps K : ℝ} [NeZero n] (S : Scheme n eps K)
    (f : GapTierPilotScale.WidthFacts n K) (rq : R ≤ steps K n) (qq : Q ≤ coarsePaid K n) :
    R + 2*S.horizon ≤ rounds K n ∧
      Q + FineCost S ≤ GapTierPilotScale.rawPaid eps K n := by
  refine ⟨Nat.add_le_add rq (Nat.mul_le_mul_left 2 S.horizon_bound), Nat.add_le_add qq ?_⟩
  have fcap : FineCost S ≤ S.horizon*(GapTierPilotScale.mesh n+1)*
    (2*n*S.smallCount + S.extraCount*S.extraCount + 2*n*S.cutCount) := min_le_right _ _
  apply fcap.trans
  rw [Nat.mul_comm S.horizon, sq]
  exact Nat.mul_le_mul (Nat.mul_le_mul f.mesh_cap S.horizon_bound)
    (Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul_left _ S.small_bound)
        (Nat.mul_le_mul S.extra_bound S.extra_bound))
      (Nat.mul_le_mul_left _ S.cut_bound))

end
end Paper01.GapTierTrial
