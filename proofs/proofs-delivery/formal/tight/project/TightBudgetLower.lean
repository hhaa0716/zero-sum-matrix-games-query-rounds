import DiagonalBinaryLower

namespace Paper01.TightBudgetLower
open Filter MeasureTheory BinaryReduction.WholeWindow
universe u

/-- Only the comparison of the two query budgets changes. The old
collision bound holds for all large dimensions and all private tapes. -/
theorem classical_budget (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (R : ℕ)
      {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (q : ℝ), q ≤ C * n * (Real.log n)^3 →
      HasAlgorithm (n:=n) μ .binary .value (1 / Real.log n) R q →
      Real.log n / (64 * Real.sqrt (Real.log (Real.log n))) < R := by
  have tend := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [DiagonalBinaryLower.budget_lower.{u} C,
    tend.eventually_ge_atTop (1:ℝ)] with n bound large
  intro _ R Ω _ μ _ q cheap alg
  apply bound R μ q (cheap.trans ?_) alg
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ large (by decide : 3 ≤ 7))
    (mul_nonneg hC (Nat.cast_nonneg n))

#print axioms classical_budget
end Paper01.TightBudgetLower
