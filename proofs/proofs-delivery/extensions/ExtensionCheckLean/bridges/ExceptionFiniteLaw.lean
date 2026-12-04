import ExtensionCheck.ExceptionRandomized
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Data.ENNReal.BigOperators

/-! The finite weighted tape used by the upper rule, as a probability measure
on the original transcript model's private-randomness space. -/
namespace Paper01.Graph.ExceptionFiniteLaw

open MeasureTheory ExceptionRandomized
open scoped Classical ENNReal

noncomputable def law (h : ℕ) (p : ℝ) : Measure (Tape h) :=
  ∑ t : Tape h, ENNReal.ofReal (weight p t) • Measure.dirac t

theorem isProbability {h : ℕ} [NeZero h] {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) :
    IsProbabilityMeasure (law h p) := by
  constructor
  simp only [law, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ => nonnegative hp h1 t), normalized p,
    ENNReal.ofReal_one]

theorem event {h : ℕ} (s : Set (Tape h)) : MeasurableSet s :=
  MeasurableSet.of_discrete

private theorem weighted_integrable {h : ℕ} (p : ℝ) (f : Tape h → ℝ) (t : Tape h) :
    Integrable f (ENNReal.ofReal (weight p t) • Measure.dirac t) :=
  (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem integrable {h : ℕ} {p : ℝ} (_hp : 0 ≤ p) (_h1 : p ≤ 1) (f : Tape h → ℝ) :
    Integrable f (law h p) :=
  integrable_finsetSum_measure.mpr (fun t _ => weighted_integrable p f t)

theorem integral_eq {h : ℕ} {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) (f : Tape h → ℝ) :
    ∫ t, f t ∂law h p = expectation p f := by
  unfold law expectation
  rw [integral_finsetSum_measure (fun t _ => weighted_integrable p f t)]
  apply Finset.sum_congr rfl
  intro t _
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (nonnegative hp h1 t)]
  rfl

theorem measureReal_eq {h : ℕ} {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) (s : Set (Tape h)) :
    (law h p).real s = expectation p (fun t => if t ∈ s then 1 else 0) := by
  rw [← integral_eq hp h1]
  simpa only [Set.indicator, Pi.one_apply] using
    (integral_indicator_one (μ := law h p) (event s)).symm

#print axioms isProbability
#print axioms integral_eq
#print axioms measureReal_eq
end Paper01.Graph.ExceptionFiniteLaw
