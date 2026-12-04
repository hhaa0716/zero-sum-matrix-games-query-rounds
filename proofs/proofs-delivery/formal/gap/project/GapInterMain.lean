import GapInterFinite
import GapInterCost
import DiagonalValueMain

/-! Matching order in batches for the smaller budget. The budget bounds
all private tapes of the upper algorithm; the converse allows an expected
budget on the worst input. -/
namespace Paper01.GapInterMain
open Filter MeasureTheory BinaryReduction.WholeWindow
noncomputable section

theorem upper : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      (GapInterCost.paid n : ℝ) ≤ C * n * (Real.log n) ^ (13/2:ℝ) ∧
      (GapInterCost.rounds n : ℝ) ≤ 2814 * DiagonalValueMain.scale n ∧
      ∀ D : InputClass, DiagAlgorithm.HardAlgorithm (n:=n) (GapInterFinite.law n) D .value
        (1 / Real.log n) (GapInterCost.rounds n) (GapInterCost.paid n) := by
  obtain ⟨C,hC,rates⟩ := GapInterCost.rates
  refine ⟨C,hC,?_⟩
  have limit := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [rates, limit.eventually_gt_atTop (1:ℝ)] with n bounds hx
  intro _
  exact ⟨bounds.1, bounds.2, fun D => GapInterFinite.finite_hard D n hx⟩

universe u
theorem lower (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (R : ℕ)
      {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (q : ℝ), q ≤ C * n * (Real.log n) ^ (13/2:ℝ) →
      HasAlgorithm (n:=n) μ .binary .value (1 / Real.log n) R q →
      Real.log n / (64 * Real.sqrt (Real.log (Real.log n))) < R := by
  have limit := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [DiagonalValueMain.lower.{u} C, limit.eventually_ge_atTop (1:ℝ)] with n hard hx
  intro _ R Ω _ μ _ q cap alg
  have mono : (Real.log n) ^ (13/2:ℝ) ≤ (Real.log n)^7 := by
    rw [←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  exact hard R μ q (cap.trans (mul_le_mul_of_nonneg_left mono (by positivity))) alg

#print axioms upper
#print axioms lower
end
end Paper01.GapInterMain
