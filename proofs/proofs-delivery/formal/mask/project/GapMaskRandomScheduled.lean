import GapMaskRandomTier
import GapMaskPoolScale

/-! The uniform-pool lower bound for the original Section 4.5 parameter
choice at every sufficiently large dimension. This compares isolated
one-paid-batch solvers for the local value. -/
open Filter MeasureTheory
namespace Paper01.GapMaskRandomScheduled
open BinaryReduction.FrontTwoBatch FrontHistLocal GapTierFirst GapTierParams
open GapMaskRandomMain GapMaskRandomTier
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω]

theorem first_pool (eps : ℝ) (he : 0 < eps) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ∀ᶠ n : ℕ in atTop, ∃ p : Numbers eps (choice eps) n, ∀ [NeZero n]
      (z : Ω → Pool eps (choice eps) n) (ask : Ω → Board n → List (Cell n))
      (out : Ω → Board n → List (Cell n × ℚ) → ℝ),
      Measurable (fun ω => (z ω).smallRows) →
      μ.map (fun ω => (z ω).smallRows) = (volume : Measure unitInterval).map
        (GapMaskOccupancy.pool n (ds eps (choice eps) n 0)) →
      ∀ η q : ℝ, η ≤ 1/(2*GapTierCost.x n) →
      (∀ A, Binary A → MeasurableSet (good (problem p z ask out) A η) ∧
        (2/3:ℝ) ≤ μ.real (good (problem p z ask out) A η)) →
      (∀ ω, (GapMaskRandomRead.charged (freeColumns (z ω)) (ask ω) : ℝ) ≤ q) →
      (n:ℝ)*ds eps (choice eps) n 0/256 ≤ q := by
  filter_upwards [GapMaskPoolScale.scheduled eps he] with n h
  obtain ⟨p,wide,space⟩ := h
  refine ⟨p,?_⟩
  intro _ z ask out me law η q tol success paid
  exact GapMaskRandomTier.first_pool p μ z ask out me law wide space η q tol success paid

#print axioms first_pool
end
end Paper01.GapMaskRandomScheduled
