import FrontExponentFloor
import FrontUpperMain

/-! Characterization of precision-dependent query exponents for a
square-root deadline in the original randomized entry-query model. -/
namespace Paper01.FrontRates
open BinaryReduction.WholeWindow Filter
open scoped Topology

/-- The same exponent surplus need not be used at different accuracies.
A constant multiple of the square-root deadline is possible exactly when
the surplus is eventually bounded away from zero. -/
theorem square_root_iff (t : Task) (a : ℝ → ℝ) :
    SquareRootPossible.{0} t a ↔ ∃ d : ℝ, 0<d ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), d ≤ a s := by
  refine ⟨positive_surplus t a, ?_⟩
  rintro ⟨d,hd,enough⟩
  let b : ℝ := min d (1/8)
  have hb : 0<b := lt_min hd (by norm_num)
  have hb8 : b ≤ 1/8 := min_le_right .. 
  have hb1 : b ≤ 1 := by linarith
  refine ⟨774/Real.sqrt b, by positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1),enough] with s hs hd'
  refine ⟨_,?_,feasible_mono t ((min_le_left d (1/8)).trans hd') (FrontUpperMain.feasible t b s hb (by linarith : b≤1/2) hs.1)⟩
  apply (FrontGridRate.rounds_le hb hb1 hs.1 hs.2.le).trans
  rw [Real.sqrt_mul hb.le]
  exact (div_div (774:ℝ) (Real.sqrt b) (Real.sqrt s)).symm.le

end Paper01.FrontRates
