import FrontGeneral
import FrontInverse
import FrontBitRates

/-! A binary-input work lower bound at every sufficiently large dimension for the
square-root batch deadline. No a priori work-exponent budget is assumed. -/
namespace Paper01.FrontBitDeadlineCost
open BinaryReduction.WholeWindow MeasureTheory
universe u

/-- The exponent, coefficient and dimension threshold precede the choice
of the task, batch cap and private probability law. -/
theorem every_dimension (K s : ℝ) (hK : 1≤K) (hs : 0<s) (fine : s<1/(144*K^2)) :
    ∃ ε : ℝ, 1/(144*K^2)<ε ∧ ∃ c : ℝ, 0<c ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ [NeZero n]
      (R : ℕ), (R:ℝ) ≤ K/Real.sqrt s →
        ∀ (t : Task) {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
          (q : ℝ), HasAlgorithm (n:=n) μ .binary t s R q → c*(n:ℝ)^(1+ε) ≤ q := by
  let a := 1/(144*K^2)
  have hk : 0<K := by linarith
  have a8 : a≤1/8 := by
    apply (div_le_iff₀ (show 0<144*K^2 by positivity)).mpr
    nlinarith [sq_nonneg (K-1)]
  obtain ⟨h,L,hh,hL,premium,gap,lifetime⟩ := FrontGeneral.rounded a s hs (max_le a8 (fine.le.trans a8))
  have clock : K/Real.sqrt s ≤ (h:ℝ)*L := by
    by_contra! earlier
    exact lt_irrefl a (FrontInverse.necessary_strict hs hk fine (lifetime.trans_lt earlier) le_rfl)
  obtain ⟨c,hc,N,lower⟩ := FrontBitRates.every_dimension.{u} h L hh (by omega) s gap
  refine ⟨1/(L:ℝ), premium, c, hc, N, ?_⟩
  intro n hn _ R deadline
  have hR : R≤h*L := by exact_mod_cast deadline.trans clock
  exact lower n hn R hR

#print axioms every_dimension
end Paper01.FrontBitDeadlineCost
