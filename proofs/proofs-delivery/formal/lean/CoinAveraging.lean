import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Average a deterministic query-counting argument over arbitrary random tapes.
Only the real algorithm's retained-success events need to be measurable. -/

open MeasureTheory

namespace HiddenPath.CoinAveraging

noncomputable def successCount {I Ω : Type*} [Fintype I] (success : I → Set Ω)
    (ω : Ω) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i => ω ∈ success i)).card

theorem uniform_inputs_upper_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {I : Type*} [Fintype I] [Nonempty I]
    (success : I → Set Ω) (hmeas : ∀ i, MeasurableSet (success i))
    {lower upper : ℝ} (hperInput : ∀ i, lower ≤ μ.real (success i))
    (hperTape : ∀ ω, (successCount success ω : ℝ) ≤ upper * (Fintype.card I : ℝ)) :
    lower ≤ upper := by
  classical
  let f (i : I) : Ω → ℝ := (success i).indicator 1
  have hf (i : I) : Integrable (f i) μ :=
    (integrable_const (1 : ℝ)).indicator (hmeas i)
  have hind (i : I) : ∫ ω, f i ω ∂μ = μ.real (success i) :=
    integral_indicator_one (hmeas i)
  have hsum (ω : Ω) : ∑ i, f i ω = (successCount success ω : ℝ) := by
    simp [successCount, f, Set.indicator_apply]
  have hpoint (ω : Ω) : ∑ i, f i ω ≤ upper * (Fintype.card I : ℝ) := by
    rw [hsum]
    exact hperTape ω
  have htotal : lower * (Fintype.card I : ℝ) ≤ upper * (Fintype.card I : ℝ) := calc
    lower * (Fintype.card I : ℝ) = ∑ _ : I, lower := by simp [mul_comm]
    _ ≤ ∑ i, μ.real (success i) := Finset.sum_le_sum (fun i _ => hperInput i)
    _ = ∑ i, ∫ ω, f i ω ∂μ := Finset.sum_congr rfl (fun i _ => (hind i).symm)
    _ = ∫ ω, ∑ i, f i ω ∂μ := (integral_finsetSum _ fun i _ => hf i).symm
    _ ≤ ∫ _ : Ω, upper * (Fintype.card I : ℝ) ∂μ :=
      integral_mono (integrable_finsetSum _ fun i _ => hf i) (integrable_const _) hpoint
    _ = upper * (Fintype.card I : ℝ) := by simp
  have hc : (0 : ℝ) < Fintype.card I := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card I)
  exact le_of_mul_le_mul_right htotal hc

#print axioms uniform_inputs_upper_bound

end HiddenPath.CoinAveraging
