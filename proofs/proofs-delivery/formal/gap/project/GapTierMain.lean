import GapTierFirstUse
import GapTierReliability
import GapTierTransfer
import GapTierNumbers

/-! Full original-model algorithm with a fixed positive amount of slack in
the exponent of its logarithmic query budget. The absolute value error is
half of the argument of Available and each tape satisfies both resource
caps. The public dimension threshold may depend on the fixed slack. -/
namespace Paper01.GapTierMain
open Filter GapTierParams GapTierTransfer
noncomputable section

theorem trials (eps : ℝ) (he : 0 < eps) :
    ∃ K : ℝ, 6150 ≤ K ∧ Trials eps K := by
  obtain ⟨K,large,all⟩ := eventually_numbers eps he
  refine ⟨K,large,?_⟩
  filter_upwards [all] with n numbers
  intro _
  exact ⟨GapTierPhysical.scheme numbers,
    GapTierReliability.reliable numbers (GapTierFirstUse.first_bound numbers)⟩

theorem upper (eps : ℝ) (he : 0 < eps) :
    ∃ C L : ℝ, 0 < C ∧ 0 < L ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∃ R Q : ℕ,
      TightActualBinary.Available n (1/Real.log n) R Q ∧
      (Q : ℝ) ≤ C*n*(Real.log n)^(3+eps) ∧
      (R : ℝ) ≤ L*(Real.log n / Real.sqrt (Real.log (Real.log n))) := by
  obtain ⟨K,large,run⟩ := trials eps he
  obtain ⟨C,pos,alg⟩ := upper_of_trials eps K he large run
  exact ⟨C,6*K,pos,by linarith,alg⟩

#print axioms trials
#print axioms upper
#print axioms GapTierTransfer.lower
end
end Paper01.GapTierMain
