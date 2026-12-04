import CurveBudgetOptimal
import CurveContinuousLower
import CurveAllTaskHigh

/-! Apply the middle-budget gate bound and the high-budget one-letter
bound to the same real budget, at a dimension threshold uniform in Q. -/
namespace Paper01.CurveBudgetOptimal
open Filter MeasureTheory BinaryReduction.WholeWindow
universe u

theorem all_lower :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (Q : ℝ), (n:ℝ)*(Real.log n)^4 ≤ Q →
      Q ≤ (n:ℝ)^2/(1000*(Real.log n)^2) →
      ∀ (D : InputClass) (t : Task) (R : ℕ), R ∈ horizons.{u} n D t (1/Real.log n) Q →
        Real.log n/(32*Real.sqrt (Real.log (Q/n))) < R := by
  have lim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [lim.eventually_ge_atTop (1:ℝ),CurveContinuousLower.middle.{u},
    CurveAllTaskHigh.upper_regime.{u}] with n hx middle high
  intro _ Q lo hi D t R feasible
  obtain ⟨Ω,m,μ,p,alg⟩ := feasible
  let := m
  let := p
  by_cases lower_regime : Real.log (Q/n) ≤ Real.log n/10
  · obtain ⟨left,_,recover⟩ := parameter hx lo hi
    exact middle (Real.log (Q/n)) left lower_regime R D t μ Q recover.ge alg
  · exact high R Q D t μ Q (le_of_not_ge lower_regime) le_rfl hi alg

#print axioms all_lower
end Paper01.CurveBudgetOptimal
