import GapTierProbe
import GapProbeRepresent
import GapTierFirst

/-! A successful physical draw fits every permissible posterior, so replacing
the explicit sampling predicate by the posterior representation predicate
can only decrease the conditional failure probability. -/
namespace Paper01.GapTierFirstUse
open Finset BinaryReduction.FrontTwoBatch FrontHistLocal Upper.IntervalSolver
open GapTierParams GapTierFirst GapTierPhysical
open scoped Classical
noncomputable section
variable {n : ℕ} [NeZero n] {eps K : ℝ}

omit [NeZero n] in
theorem good_represents (p : Numbers eps K n) (A : Board n)
    (unit : ∀ i j, mat A i j ∈ Set.Icc (0:ℝ) 1) (P Q : Mix (Fin n)) (z : Pool eps K n)
    (cover : GapTierProbe.good p A P Q z) : represented p A unit P Q z := by
  have mono : Monotone (level eps n) := by
    intro i j ij
    change min (a eps n * (2:ℝ)^i.val) _ ≤ min (a eps n * (2:ℝ)^j.val) _
    exact min_le_min (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ij) (by linarith [p.min_scale])) le_rfl
  have total : (∑ _ : Fin (H eps n+1), perTier eps n) ≤ delta n := by
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, D] using p.total_repr
  exact GapProbeRepresent.covered (assignment eps K n) (tail eps n) (level eps n)
    (fun _ => perTier eps n) (B eps n) (delta n) mono rfl total (GapTierProbe.picks eps K n)
    (GapTierProbe.subset eps K n) (p.sizes_pos 0) (tails_nonneg p) A unit P Q z cover

theorem first_bound (p : Numbers eps K n) : FirstBound p := by
  intro A unit P Q
  apply le_trans _ (GapTierProbe.covered_bound p A unit P Q)
  apply sum_le_sum
  intro z _
  have w : 0 ≤ GapExecDraw.probeWeight P Q z := by
    rw [← (GapExecDraw.probe_atom P Q z).2]
    exact MeasureTheory.measureReal_nonneg
  apply mul_le_mul_of_nonneg_left _ w
  by_cases cov : GapTierProbe.good p A P Q z
  · simp [GapThresholdCoverTree.miss,cov,good_represents p A unit P Q z cov]
  · by_cases fit : represented p A unit P Q z <;> simp [GapThresholdCoverTree.miss,cov,fit]

#print axioms first_bound
end
end Paper01.GapTierFirstUse
