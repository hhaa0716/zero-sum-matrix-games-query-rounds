import PairUniformBase
import PairSharperPointwise

/-! The former paper-only query exponent now holds over all sufficiently
large dimensions, for either task tested separately in paper 01. -/
namespace Paper01.PairUniform
open PairUniformBase MeasureTheory Filter NearModel
universe u

theorem one_percent :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ [NeZero n] (R : ℕ), R ≤ 200 →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (q : ℝ), (HasAlgorithm (n:=n) μ .value (1/200) R q ∨
          HasAlgorithm (n:=n) μ .gap (1/100) R q) → c*(n:ℝ)^(1+1/990:ℝ) ≤ q := by
  apply from_powers (1+1/990) (1/100000) (by norm_num) (by norm_num) 4950 (by decide)
  obtain ⟨M,hard⟩ := PairSharperPointwise.power_cost.{u}
  filter_upwards [eventually_ge_atTop M] with k hk
  intro _ R hR Ω _ μ _ q alg
  have hq : 0 ≤ q := alg.elim budget_nonneg budget_nonneg
  have pos : 0 < PairSharperScale.dimension k := NeZero.pos (k^4950)
  have bound := hard k hk pos R hR q hq μ alg
  change (1 / 100000 : ℝ) * (PairSharperScale.dimension k : ℝ)^(1+1/990:ℝ) ≤ q
  calc
    _ = (PairSharperScale.dimension k : ℝ)^(1+1/990:ℝ) / 100000 := by ring
    _ ≤ q := bound.le

#print axioms one_percent
end Paper01.PairUniform
