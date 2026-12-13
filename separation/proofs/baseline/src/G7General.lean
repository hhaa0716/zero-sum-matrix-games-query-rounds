import G7Nash
import Edge2StairRates

namespace Complexity
open Paper01 Paper01.Adaptive Paper01.PathCollision Paper01.FirstReadNormalForm
open Paper01.ValueQueryModel Paper01.Upper.IntervalSolver Paper01.Upper.OutputMatch
open BinaryReduction.WholeWindow MeasureTheory Bandit Filter Real RangeProof
noncomputable section
universe u
variable {n : ℕ} [NeZero n] {D : InputClass} {s Q : ℝ} {t : BinaryReduction.WholeWindow.Task}

open Edge2.Coarse.Stair

theorem bimatrix {ε : ℝ} (h : 0 ≤ ε) (h1 : ε < 1/2) (b : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {Ω : Type u} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] {Q : ℝ}, General n μ ε Q → b*n ≤ Q := by
  rcases h.eq_or_lt with rfl|p
  · have d := diverges 2
    obtain ⟨c,hc,H⟩ := Edge2.Coarse.Stair.lower.{u} 1 (by decide) (1/4) (by norm_num) (by norm_num)
    have up : Tendsto (fun n : ℕ => logN 2 n) atTop atTop := d.comp tendsto_natCast_atTop_atTop
    filter_upwards [H,eventually_ge_atTop (1:ℕ),up.eventually (eventually_ge_atTop (b/c))]
      with k hk k1 a
    let : NeZero k := ⟨by omega⟩
    intro Ω m μ prob q alg
    apply le_trans _ (hk _ (by norm_num : (2:ℝ)*0 ≤ 1/4) μ (Or.inl (reduction alg)))
    linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp a) (Nat.cast_nonneg k)]
  · filter_upwards [superlinear.{u} (2*ε) (by linarith) (by linarith) b,
      eventually_ge_atTop (1:ℕ)] with k hk k1
    let : NeZero k := ⟨by omega⟩
    intro Ω m μ prob q alg
    exact hk μ (Or.inl (reduction alg))

theorem bimatrix_loglog {ε : ℝ} (h : 0 ≤ ε) (h1 : ε < 1/4) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ {Ω : Type u} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] {Q : ℝ}, General n μ ε Q → c*n*log (log n) ≤ Q := by
  obtain ⟨c,hc,H⟩ := Edge2.Coarse.coarseLower.{u} (ε+1/4) (by linarith) (by linarith)
  refine ⟨c,hc,?_⟩
  filter_upwards [H,eventually_ge_atTop (1:ℕ)] with k hk k1
  let : NeZero k := ⟨by omega⟩
  intro Ω m μ prob q alg
  exact hk _ (by linarith : 2*ε ≤ ε+1/4) μ (Or.inl (reduction alg))

#print axioms bimatrix
#print axioms bimatrix_loglog
end
end Complexity

