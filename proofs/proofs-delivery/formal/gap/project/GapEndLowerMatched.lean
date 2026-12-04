import GapEndLowerMain
import GapEndLowerTrivial
import GapEndModelCap

/-! A common original-model statement on the narrow endpoint promise,
with an explicit zero-query contrast at the tolerance threshold. -/
open MeasureTheory Filter
namespace Paper01.GapEndLowerMatched
open GapEndLowerFinite
universe u

theorem trivial {n : ℕ} [NeZero n] {x : ℝ} (hx : 0 < x)
    {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    EndpointAlgorithm μ n x (1/x) 0 0 := GapEndLowerTrivial.trivial μ n hx

theorem matched (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      IsProbabilityMeasure (GapEndLaw.law n 2) ∧
      EndpointAlgorithm (GapEndLaw.law n 2) n (Real.log n) (1/(Real.log n-1))
        (GapEndModel.rounds n 2+1) (GapEndModel.budget n 2) ∧
      ((GapEndModel.rounds n 2+1:ℕ):ℝ) ≤ 12004*Real.log n/Real.log (Real.log n)+1 ∧
      (GapEndModel.budget n 2:ℝ) ≤ 160000*(n:ℝ)*(Real.log n)^2*Real.sqrt (Real.log n) ∧
      ∀ (R : ℕ) {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
        [IsProbabilityMeasure μ] (q : ℝ), q ≤ C*n*(Real.log n)^3 →
        EndpointAlgorithm μ n (Real.log n) (1/(Real.log n-1)) R q →
        Real.log n/(32*Real.log (Real.log n)) < R := by
  have limit := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have second := Real.tendsto_log_atTop.comp limit
  filter_upwards [GapEndLowerMain.lower.{u} C hC,limit.eventually_ge_atTop (200000:ℝ),
    second.eventually_ge_atTop (4:ℝ)] with n hard hx hy
  intro _
  have ub := GapEndModelCap.bounds n hx hy
  exact ⟨GapEndResult.probability (n:=n) 2,GapEndModelCap.algorithm n hx hy,
    ub.1,ub.2,hard⟩

#print axioms trivial
#print axioms matched
end Paper01.GapEndLowerMatched
