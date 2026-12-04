import CoinAveraging

/-! A cap on the number of hard inputs solved by each random tape is
incompatible with a two-thirds guarantee on every input if the cap is too small. -/
namespace Paper01.FrontCoarseCount

open MeasureTheory HiddenPath.CoinAveraging

theorem contradiction {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E : I → Set Ω)
    (hm : ∀ i, MeasurableSet (E i)) (ho : ∀ i, (2/3 : ℝ) ≤ μ.real (E i))
    {L : ℝ} (cap : ∀ ω, (successCount E ω : ℝ) ≤ L)
    (hlt : L < (Fintype.card I : ℝ)*(2/3)) : False := by
  classical
  cases isEmpty_or_nonempty I with
  | inl empty =>
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure μ
    have hL := (Nat.cast_nonneg (α := ℝ) (successCount E ω)).trans (cap ω)
    simp only [Fintype.card_eq_zero, Nat.cast_zero, zero_mul, not_lt_of_ge hL] at hlt
  | inr inhabited =>
    have hc : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
    have bound := uniform_inputs_upper_bound μ E hm ho (upper := L / Fintype.card I)
      (fun ω => by simpa only [div_mul_cancel₀ _ hc.ne'] using cap ω)
    exact (not_lt_of_ge ((le_div_iff₀ hc).mp bound)) (by simpa only [mul_comm] using hlt)

end Paper01.FrontCoarseCount
