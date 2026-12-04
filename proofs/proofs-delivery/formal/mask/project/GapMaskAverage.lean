import CoinAveraging
import Mathlib.Data.Fintype.Card

/-! Averaging the number of recoverable binary masks over a private random tape. -/
open MeasureTheory HiddenPath.CoinAveraging
open scoped Classical
namespace Paper01.GapMaskAverage
noncomputable section
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

/-- A protocol recovering at most `2^q` masks on each tape can give every
input success probability at most `2^q / 2^d`, for `d` hidden bits. -/
theorem probability (μ : Measure Ω) [IsProbabilityMeasure μ]
    (success : (ι → Bool) → Set Ω) (meas : ∀ θ, MeasurableSet (success θ))
    {q : ℕ} {p : ℝ} (win : ∀ θ, p ≤ μ.real (success θ))
    (count : ∀ ω, successCount success ω ≤ 2^q) :
    p ≤ (2:ℝ)^q / 2^(Fintype.card ι) := by
  apply uniform_inputs_upper_bound μ success meas win
  intro ω
  have card : (Fintype.card (ι → Bool) : ℝ) = (2:ℝ)^(Fintype.card ι) := by
    simp
  rw [card,div_mul_cancel₀ _ (by positivity)]
  exact_mod_cast count ω

/-- In particular probability greater than one half already forces the
entire hidden strip into the worst-case budget. -/
theorem necessary (μ : Measure Ω) [IsProbabilityMeasure μ]
    (success : (ι → Bool) → Set Ω) (meas : ∀ θ, MeasurableSet (success θ))
    {q : ℕ} {p : ℝ} (hp : 1/2 < p) (win : ∀ θ, p ≤ μ.real (success θ))
    (count : ∀ ω, successCount success ω ≤ 2^q) : Fintype.card ι ≤ q := by
  by_contra! hsmall
  have h := probability μ success meas win count
  have hpow : (2:ℝ)^(q+1) ≤ 2^(Fintype.card ι) :=
    pow_le_pow_right₀ (by norm_num) hsmall
  rw [pow_succ] at hpow
  have upper : (2:ℝ)^q/2^(Fintype.card ι) ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  exact (not_lt_of_ge (h.trans upper)) hp

#print axioms probability
#print axioms necessary
end
end Paper01.GapMaskAverage
