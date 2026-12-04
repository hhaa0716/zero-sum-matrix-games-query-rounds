import FrontRatesAll
import FrontLargePremium
import FrontUpperBroad

/-! Dimension-independent, uniform work--batch bounds for all subquadratic
exponent premia on bounded rational zero-sum matrices. -/
namespace Paper01.FrontGlobalRate

open BinaryReduction.WholeWindow FrontRates
universe u
noncomputable section

/-- On every exponent strictly below the quadratic endpoint the lower bound
holds for any dimension-independent family of private-coin strategies. -/
theorem global_lower (t : Task) {a s : ℝ} (_ha : 0≤a) (ha1 : a<1) (hs : 0<s)
    (hs8 : s≤1/8) (R : ℕ) (run : Feasible.{u} t a s R) :
    1/(24*Real.sqrt (s*max a s)) < (R:ℝ) := by
  by_cases small : a ≤ 1/8
  · have pos : 0 < Real.sqrt (s*max a s) := Real.sqrt_pos.mpr
      (mul_pos hs (hs.trans_le (le_max_right ..)))
    apply lt_of_le_of_lt _ (uniform_lower_all t a s hs (max_le small hs8) R run)
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    linarith
  · exact FrontLargePremium.lower t (le_of_not_ge small) ha1 hs hs8 R run

/-- One feasible protocol suffices throughout the three parameter ranges:
the near-linear endpoint, the two-scale schedule, and the fixed 1/8 schedule. -/
theorem global_upper (t : Task) {a s : ℝ} (ha : 0≤a) (ha1 : a≤1) (hs : 0<s)
    (hs1 : s≤1) : ∃ R : ℕ, Feasible.{0} t a s R ∧
    (R:ℝ) ≤ 2322/Real.sqrt (s*max a s) := by
  by_cases lo : a ≤ s
  · obtain ⟨R,run,cost⟩ := FrontUpperBridge.nearlinear_rate t a s ha lo hs hs1
    exact ⟨R,run,cost.trans (div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))⟩
  · by_cases broad : 1/8 ≤ a
    · obtain ⟨R,cost,run⟩ := FrontUpperBroad.frontier t a s broad ha1 hs hs1
      exact ⟨R,run,cost⟩
    · have sa := lt_of_not_ge lo
      have apos := hs.trans sa
      refine ⟨_,FrontUpperMain.feasible t a s apos (by linarith) hs,?_⟩
      rw [max_eq_left sa.le, mul_comm s a]
      exact (FrontGridRate.rounds_le apos ha1 hs hs1).trans
        (div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))

end
end Paper01.FrontGlobalRate
