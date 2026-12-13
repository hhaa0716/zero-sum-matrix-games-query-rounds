import R5Minimum
import Q5Bounds

namespace RoundBudget
open Real MeasureTheory Paper01 Paper01.FirstReadNormalForm BinaryReduction.WholeWindow
open scoped Classical
noncomputable section
variable {n R h L m : ℕ} {s p q a : ℝ} {D : InputClass} {task : Task}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Uniform theorem at the literal expected query cap Q, with a separate
finite pathwise estimator. The least expected-budget batch count is attained. -/
theorem theorem13 (hs : 0<s) (hs1 : s<1) :
    ∃ C : ℝ, 1 ≤ C ∧ exactSpec s C :=
  combine13 hs hs1 (Review.upper13 hs hs1)

#print axioms theorem13
end
end RoundBudget

