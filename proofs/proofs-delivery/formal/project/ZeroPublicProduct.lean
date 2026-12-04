import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-! The verifier uses randomness independent of the candidate algorithm.
Its contribution to expected work is the actual rejection probability
multiplied by the price of a full-board fallback. -/
namespace Paper01.Upper.ZeroPublicProduct
open MeasureTheory
open scoped Classical
noncomputable section
variable {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]

theorem bound (μ : Measure Ω) (ν : Measure Z) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (bad : Set (Ω × Z)) (basebad : Set Ω) (ζ : ℝ) (hζ : 0 ≤ ζ)
    (hB : MeasurableSet bad) (hbase : MeasurableSet basebad) (hprob : μ.real basebad ≤ ζ)
    (conditional : ∀ w ∉ basebad, ν.real (Prod.mk w ⁻¹' bad) ≤ 2 * ζ) :
    (μ.prod ν).real bad ≤ 3 * ζ := by
  let ind := basebad.indicator (fun _ => (1:ℝ))
  have hi : Integrable ind μ := (integrable_const 1).indicator hbase
  calc
    _ = ∫ w, ν.real (Prod.mk w ⁻¹' bad) ∂μ := by
      simp only [measureReal_def, Measure.prod_apply hB]
      exact (integral_toReal (measurable_measure_prodMk_left hB).aemeasurable
        (Filter.Eventually.of_forall (fun _ => measure_lt_top _ _))).symm
    _ ≤ ∫ w, 2 * ζ + ind w ∂μ := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => measureReal_nonneg))
        ((integrable_const (2*ζ)).add hi)
      apply Filter.Eventually.of_forall
      intro w
      change ν.real (Prod.mk w ⁻¹' bad) ≤ 2*ζ + ind w
      by_cases hw : w ∈ basebad
      · simpa only [ind, Set.indicator_of_mem hw] using
          (show ν.real (Prod.mk w ⁻¹' bad) ≤ 2*ζ+1 by
            linarith [measureReal_le_one (μ:=ν) (s:=Prod.mk w ⁻¹' bad)])
      · simpa only [ind, Set.indicator_of_notMem hw, add_zero] using conditional w hw
    _ = 2*ζ + μ.real basebad := by
      rw [integral_add (integrable_const _) hi]
      simp [ind, hbase]
    _ ≤ _ := by linarith

theorem cost_bound (μ : Measure Ω) [IsProbabilityMeasure μ] (bad : Set Ω)
    (hbad : MeasurableSet bad) (F : Ω → ℝ) (Q fallback : ℝ) (hF : Measurable F)
    (hpos : ∀ p, 0 ≤ F p) (point : ∀ p, F p ≤ Q + (if p ∈ bad then fallback else 0)) :
    (∫ p, F p ∂μ) ≤ Q + μ.real bad * fallback := by
  let extra := bad.indicator (fun _ => fallback)
  have hi : Integrable extra μ := (integrable_const fallback).indicator hbad
  have major : Integrable (fun p => Q + extra p) μ := (integrable_const Q).add hi
  have leMajor (p : Ω) : F p ≤ Q + extra p := by simpa [extra, Set.indicator] using point p
  have intF : Integrable F μ := by
    apply major.mono' hF.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro p
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hpos p)] using leMajor p
  calc
    _ ≤ ∫ p, Q + extra p ∂μ := integral_mono intF major leMajor
    _ = _ := by rw [integral_add (integrable_const Q) hi]; simp [extra, hbad]

#print axioms bound
#print axioms cost_bound
end
end Paper01.Upper.ZeroPublicProduct
