import DiagFiniteUpper
import DiagTotals
import DiagonalBinaryLower

/-! The matching diagonal in the original paid-entry private-randomness model.
The upper budget constant is absolute. The converse permits every fixed
budget constant, with a dimension threshold independent of the algorithm. -/
namespace Paper01.DiagonalValueMain
open Filter MeasureTheory BinaryReduction.WholeWindow
noncomputable section

abbrev scale (n : ℕ) : ℝ := Real.log n / Real.sqrt (Real.log (Real.log n))

theorem upper : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      (DiagParams.paid n : ℝ) ≤ C * n * (Real.log n)^7 ∧
      (DiagParams.rounds n : ℝ) ≤ 2807 * scale n ∧
      ∀ D : InputClass, HasAlgorithm (n:=n) (DiagFiniteUpper.law n) D .value
        (1 / Real.log n) (DiagParams.rounds n) (DiagParams.paid n) := by
  obtain ⟨C, hC, hq⟩ := DiagTotals.paid_bound
  refine ⟨C, hC, ?_⟩
  have tend := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hq, DiagTotals.rounds_bound, tend.eventually_gt_atTop (1:ℝ)] with n qb rb hn
  intro _
  exact ⟨qb, rb, fun D => DiagFiniteUpper.finite D n hn⟩

/-- Each run uses o(log n) batches. The converse below has the same
log(log n) improvement and only needs binary inputs. -/
theorem sublog (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (DiagParams.rounds n : ℝ) < c * Real.log n :=
  DiagTotals.rounds_sublog c hc

universe u
theorem lower (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (R : ℕ)
      {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (q : ℝ), q ≤ C * n * (Real.log n)^7 →
      HasAlgorithm (n:=n) μ .binary .value (1 / Real.log n) R q →
      Real.log n / (64 * Real.sqrt (Real.log (Real.log n))) < R :=
  DiagonalBinaryLower.budget_lower C

#print axioms upper
#print axioms sublog
#print axioms lower
end
end Paper01.DiagonalValueMain
