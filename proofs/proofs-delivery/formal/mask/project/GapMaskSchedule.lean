import GapMaskProbe
import GapTierFirst

/-! Instantiation for a fixed realization of both actual sampling pools
of the inverse-logarithmic multiscale algorithm. -/
namespace Paper01.GapMaskSchedule
open GapTierParams GapTierPhysical GapTierFirst GapTierCost
open GapExecSolver GapMaskProbe
noncomputable section
variable {eps K : ℝ} {n : ℕ}

/-- Every supplementary mass bound permits moving 2/log(n) of a
first-tier point mass to an arbitrary action. -/
theorem schedule_caps (p : Numbers eps K n) :
    0 ≤ 2/x n ∧ 2/x n ≤ 1 ∧ ∀ k, 2/x n ≤ tail eps n k := by
  have hx : 2 ≤ x n := by linarith [p.min_scale, p.actual_scale]
  have xpos : 0 < x n := by linarith
  refine ⟨by positivity, (div_le_one xpos).mpr hx,?_⟩
  intro k
  have pos : 0 < level eps n k := by linarith [scale_lower p k.val]
  have lim : level eps n k ≤ x n/10 := min_le_right _ _
  refine (div_le_div_iff₀ xpos pos).mpr ?_
  have base := mul_le_mul_of_nonneg_right p.B_one xpos.le
  linarith

/-- No uniform evaluator can be valid for two distinct completions of
any entry on a realized base row or base column, even at the full
valuation tolerance 1/(2 log n). -/
theorem fixed_pool (p : Numbers eps K n) (z : Pool eps K n)
    {A B : Fin n → Fin n → ℝ} (hA : Binary A) (hB : Binary B)
    {out : (Fin n → ℝ) → (Fin n → ℝ) → ℝ} {e : ℝ} (tol : e ≤ 1/(2*x n))
    (ga : Accurate (cumulative (assignment eps K n) z.smallRows z.largeRows)
      (cumulative (assignment eps K n) z.smallCols z.largeCols)
      (tail eps n) A out e)
    (gb : Accurate (cumulative (assignment eps K n) z.smallRows z.largeRows)
      (cumulative (assignment eps K n) z.smallCols z.largeCols)
      (tail eps n) B out e) (i j : Fin n)
    (pos : i∈Set.range z.smallRows ∨ j∈Set.range z.smallCols) :
    A i j = B i j := by
  have hx : 0 < x n := by linarith [p.x_one]
  have sep : 2*e < 2/x n := by
    have h := (le_div_iff₀ (show 0 < 2*x n by positivity)).1 tol
    apply (lt_div_iff₀ hx).2
    linarith
  obtain ⟨ht,ht1,hb⟩ := schedule_caps p
  have a : Fin (ds eps K n 0) := ⟨0,p.sizes_pos 0⟩
  refine strips_agree (prefix_mono ..) (prefix_mono ..) ?_ ?_ ht ht1 hb sep hA hB ga gb i j ?_
  · exact ⟨_,Or.inl ⟨a,rfl⟩⟩
  · exact ⟨_,Or.inl ⟨a,rfl⟩⟩
  · simpa only [prefix_zero] using pos

#print axioms fixed_pool
end
end Paper01.GapMaskSchedule
