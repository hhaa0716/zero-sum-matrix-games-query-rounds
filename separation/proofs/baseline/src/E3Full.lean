import Edge2Coarse
import E3Resize

namespace RangeProof
open Real Filter Edge2 MeasureTheory Paper01.FirstReadNormalForm BinaryReduction.WholeWindow
noncomputable section
universe u

/-- Uniform over all precisions at the indicated dimensions. The query cost F
in this namespace already includes the outside factor n. -/
theorem strategy_lower {s0 : ℝ} (h0 : 0 < s0) (h1 : s0 < 1/2) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, 0<s → s≤s0 →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {Q : ℝ},
      (HaltingColumn n μ s Q ∨ Finds n μ s Q) → c*F n s ≤ Q := by
  obtain ⟨a,ha,h⟩ := precise.{u}
  obtain ⟨b,hb,g⟩ := Coarse.coarseLower.{u} s0 h0 h1
  have big : ∀ᶠ n : ℕ in atTop, 2305 ≤ log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  refine ⟨min a (b/4608),lt_min ha (by positivity),?_⟩
  filter_upwards [h,g,big] with n hp hc hl
  intro s hs hs0 Ω m μ prob q run
  have hD : 0 ≤ D n s := le_min (by positivity) (div_nonneg (by linarith) (by positivity))
  have hF : 0 ≤ F n s := mul_nonneg (by positivity) (log_nonneg (by linarith))
  rcases le_or_gt s (1/48) with l|l
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hF).trans (hp s hs l μ run)
  · apply (mul_le_mul_of_nonneg_right (min_le_right _ _) hF).trans
    apply (mul_le_mul_of_nonneg_left (coarseSize l hl) (by positivity : 0 ≤ b/4608)).trans
    exact le_trans (le_of_eq (by ring)) (hc s hs0 μ run)

theorem strategy_paper {s0 : ℝ} (h0 : 0 < s0) (h1 : s0 < 1/2) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ s : ℝ, 0<s → s≤s0 →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {D : InputClass} {R : ℕ} {Q : ℝ},
      (FirstReadAlgorithm (n:=n) μ D .gap s R Q ∨ FirstReadAlgorithm (n:=n) μ D .both s R Q) →
      c*F n s ≤ Q := by
  obtain ⟨c,hc,h⟩ := strategy_lower.{u} h0 h1
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with n hn
  intro nz s hs hle Ω m μ prob D R Q run
  exact hn s hs hle μ (Or.inr (pair run))

#print axioms strategy_lower
#print axioms strategy_paper
end
end RangeProof

