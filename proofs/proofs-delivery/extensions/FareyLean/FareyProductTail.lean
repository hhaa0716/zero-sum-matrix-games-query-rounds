import FareyDyadic

/-! Probability-tape version of the Appendix E tail estimate. Each stage may
use a different, possibly continuous, random tape. The normed finite sums in
`FareyDyadic` and the product-measure result here agree on discrete tapes. -/

namespace Paper01.FareyProductTail

open MeasureTheory Finset
open scoped Classical
noncomputable section

variable {k : ℕ} {Ω : Fin k → Type*} [∀ i, MeasurableSpace (Ω i)]

/-- An observable sufficient condition for reaching stage `j` is not needed:
survival implies that all earlier individual width tests failed. The
resulting larger rectangular event is used only as a cost upper bound. -/
def prefixFailures (good : (i : Fin k) → Set (Ω i)) (j : Fin k) : Set ((i : Fin k) → Ω i) :=
  ((Iio j : Finset (Fin k)) : Set (Fin k)).pi (fun i => (good i)ᶜ)

theorem measurable_prefix (good : (i : Fin k) → Set (Ω i))
    (hm : ∀ i, MeasurableSet (good i)) (j : Fin k) : MeasurableSet (prefixFailures good j) := by
  apply (measurableSet_pi (Finset.countable_toSet _)).mpr
  exact Or.inl fun i _ => (hm i).compl

/-- No independence hypothesis appears in this statement: the sampler uses
the product of the actual laws chosen for the successive stages. -/
theorem prefix_mass (μ : (i : Fin k) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (good : (i : Fin k) → Set (Ω i)) (hm : ∀ i, MeasurableSet (good i))
    (hp : ∀ i, 5/6 ≤ (μ i).real (good i)) (j : Fin k) :
    (Measure.pi μ).real (prefixFailures good j) ≤ (1/6 : ℝ)^(j:ℕ) := by
  have hbad (i : Fin k) : (μ i).real (good i)ᶜ ≤ 1/6 := by
    rw [measureReal_compl (hm i), probReal_univ]
    linarith [hp i]
  calc
    _ = ∏ i ∈ Iio j, (μ i).real (good i)ᶜ := by
      simp only [prefixFailures, Measure.real, Measure.pi_pi_finset, ENNReal.toReal_prod]
    _ ≤ ∏ _ ∈ Iio j, (1/6 : ℝ) :=
      Finset.prod_le_prod (fun _ _ => measureReal_nonneg) (fun i _ => hbad i)
    _ = _ := by simp

def envelope (good : (i : Fin k) → Set (Ω i)) (B : ℝ) (z : (i : Fin k) → Ω i) : ℝ :=
  ∑ j : Fin k, (prefixFailures good j).indicator (fun _ => B * (2:ℝ)^(j:ℕ)) z

/-- Integrability and the explicit geometric bound on a pathwise upper
envelope. A cheaper early certificate can only further decrease the charge. -/
theorem expected_envelope (μ : (i : Fin k) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (good : (i : Fin k) → Set (Ω i)) (hm : ∀ i, MeasurableSet (good i))
    (hp : ∀ i, 5/6 ≤ (μ i).real (good i)) (B : ℝ) (hB : 0 ≤ B) :
    Integrable (envelope good B) (Measure.pi μ) ∧
      (∫ z, envelope good B z ∂Measure.pi μ) ≤ 3/2 * B := by
  have integ (j : Fin k) : Integrable ((prefixFailures good j).indicator
      (fun _ => B * (2:ℝ)^(j:ℕ))) (Measure.pi μ) :=
    (integrable_const _).indicator (measurable_prefix good hm j)
  constructor
  · exact integrable_finsetSum _ fun j _ => integ j
  unfold envelope
  rw [integral_finsetSum _ fun j _ => integ j]
  calc
    _ ≤ ∑ j : Fin k, B * (1/3 : ℝ)^(j:ℕ) := by
      apply Finset.sum_le_sum
      intro j _
      rw [integral_indicator_const _ (measurable_prefix good hm j), smul_eq_mul]
      calc
        _ ≤ (1/6 : ℝ)^(j:ℕ) * (B * 2^(j:ℕ)) :=
          mul_le_mul_of_nonneg_right (prefix_mass μ good hm hp j) (by positivity)
        _ = B * (1/3 : ℝ)^(j:ℕ) := by
          rw [mul_left_comm, ← mul_pow]; norm_num
    _ = B * ((3/2) * (1 - (1/3:ℝ)^k)) := by
      rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j => (1/3:ℝ)^j),
        FareyDyadic.geometric_tail]
    _ ≤ _ := by
      have hpow : 0 ≤ (1/3 : ℝ)^k := by positivity
      nlinarith [mul_nonneg hB hpow]

/-- A measurable total fee dominated by the rectangular survival events
inherits the same expected cost, allowing exact stopping before the first
successful width test. -/
theorem stopped_fee (μ : (i : Fin k) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (good : (i : Fin k) → Set (Ω i)) (hm : ∀ i, MeasurableSet (good i))
    (hp : ∀ i, 5/6 ≤ (μ i).real (good i)) (B : ℝ) (hB : 0 ≤ B)
    (fee : (j : Fin k) → ((i : Fin k) → Ω i) → ℝ)
    (hint : ∀ j, Integrable (fee j) (Measure.pi μ))
    (cap : ∀ j z, fee j z ≤ B * (2:ℝ)^(j:ℕ))
    (stop : ∀ j z i, i < j → z i ∈ good i → fee j z = 0) :
    (∫ z, ∑ j, fee j z ∂Measure.pi μ) ≤ 3/2 * B := by
  have E := expected_envelope μ good hm hp B hB
  refine (integral_mono (integrable_finsetSum _ fun j _ => hint j) E.1 ?_).trans E.2
  intro z
  apply Finset.sum_le_sum
  intro j _
  by_cases h : z ∈ prefixFailures good j
  · rw [Set.indicator_of_mem h]; exact cap j z
  · rw [Set.indicator_of_notMem h]
    simp only [prefixFailures, Set.mem_pi, Finset.mem_coe, Finset.mem_Iio, Set.mem_compl_iff,
      not_forall, not_not] at h
    obtain ⟨i, hi, hg⟩ := h
    exact (stop j z i hi hg).le

end
end Paper01.FareyProductTail
