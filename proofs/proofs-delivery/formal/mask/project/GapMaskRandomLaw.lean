import Mathlib

/-! A finite population of strong/weak comparisons on a common private tape.
The third event says that the initial pool contains a witness for this group. -/
namespace Paper01.GapMaskRandomLaw
open MeasureTheory Finset
open scoped Classical
noncomputable section

variable {H J Ω : Type*} [Fintype H] [Fintype J] [MeasurableSpace Ω]

private theorem inter_lower (μ : Measure Ω) [IsProbabilityMeasure μ] (s t : Set Ω)
    (ht : MeasurableSet t) : μ.real s + μ.real t - 1 ≤ μ.real (s ∩ t) := by
  have upper : μ.real (s ∪ t) ≤ 1 := measureReal_le_one
  linarith [measureReal_union_add_inter (μ := μ) (s := s) ht]

theorem lower (μ : Measure Ω) [IsProbabilityMeasure μ]
    (strong weak : H → J → Set Ω) (hit : H → Set Ω) (e q f : ℝ)
    (sm : ∀ h j, MeasurableSet (strong h j))
    (wm : ∀ h j, MeasurableSet (weak h j))
    (hm : ∀ h, MeasurableSet (hit h))
    (sw : ∀ h j, (2/3 : ℝ) ≤ μ.real (strong h j))
    (ww : ∀ h j, (2/3 : ℝ) ≤ μ.real (weak h j))
    (hw : ∀ h, 1 - e ≤ μ.real (hit h))
    (counted : ∀ ω, ((univ.filter (fun z : H × J =>
      ω ∈ strong z.1 z.2 ∧ ω ∈ weak z.1 z.2 ∧ ω ∈ hit z.1)).card : ℝ)
        ≤ q + (Fintype.card H : ℝ) * f) :
    (Fintype.card H : ℝ) * (Fintype.card J : ℝ) * (1/3 - e) -
      (Fintype.card H : ℝ) * f ≤ q := by
  classical
  let joint (z : H × J) := strong z.1 z.2 ∩ (weak z.1 z.2 ∩ hit z.1)
  have jm (z : H × J) : MeasurableSet (joint z) :=
    (sm z.1 z.2).inter ((wm z.1 z.2).inter (hm z.1))
  have mass (z : H × J) : 1/3 - e ≤ μ.real (joint z) := by
    have first := inter_lower μ (weak z.1 z.2) (hit z.1) (hm z.1)
    have both := inter_lower μ (strong z.1 z.2) (weak z.1 z.2 ∩ hit z.1)
      ((wm z.1 z.2).inter (hm z.1))
    dsimp [joint]
    linarith [sw z.1 z.2, ww z.1 z.2, hw z.1]
  let ind (z : H × J) : Ω → ℝ := (joint z).indicator 1
  have hi (z : H × J) : Integrable (ind z) μ := (integrable_const _).indicator (jm z)
  have point (ω : Ω) : (∑ z, ind z ω) ≤ q + (Fintype.card H : ℝ)*f := by
    simpa [ind,joint,Set.indicator_apply] using counted ω
  have ub := integral_mono (integrable_finsetSum _ fun z _ => hi z)
    (integrable_const (q + (Fintype.card H : ℝ)*f)) point
  rw [integral_finsetSum _ (fun z _ => hi z), integral_const] at ub
  simp only [probReal_univ,one_smul] at ub
  have term (z : H × J) : (1/3-e) ≤ ∫ ω, ind z ω ∂μ := by
    simpa [ind,integral_indicator_one (jm z)] using mass z
  have low := sum_le_sum (s := (univ : Finset (H × J))) (fun z _ => term z)
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul] at low
  linarith

#print axioms lower
end
end Paper01.GapMaskRandomLaw
