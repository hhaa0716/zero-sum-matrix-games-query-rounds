import PairPadTransfer
import PairPowerExtend

/-! Dimension-uniform interpolation of lower bounds for the one-percent
tasks. The constants and the large-dimension threshold precede the choice
of private probability space, number of batches, and expected cost. -/
namespace Paper01.PairUniformBase
open NearModel MeasureTheory Filter
universe u

abbrev feasible {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    (n : ℕ) [NeZero n] (R : ℕ) (q : ℝ) :=
  HasAlgorithm (n:=n) μ .value (1/200) R q ∨ HasAlgorithm (n:=n) μ .gap (1/100) R q

theorem budget_nonneg {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} [NeZero n] {t : Task} {ε q : ℝ} {R : ℕ}
    (alg : HasAlgorithm (n:=n) μ t ε R q) : 0 ≤ q := by
  obtain ⟨_,_,perform⟩ := alg
  have zeroCase := perform (fun _ _ => 0) (fun _ _ => Or.inl rfl)
  exact (integral_nonneg (fun _ => Nat.cast_nonneg _)).trans zeroCase.cost

theorem from_powers (e c : ℝ) (he : 0 ≤ e) (hc : 0 < c) (p : ℕ) (hp : 0 < p)
    (hard : ∀ᶠ k : ℕ in atTop,
      ∀ [NeZero (k^p)] (R : ℕ), R ≤ 200 → ∀ {Ω : Type u} [MeasurableSpace Ω]
        (μ : Measure Ω) [IsProbabilityMeasure μ] (q : ℝ), feasible μ (k^p) R q →
          c*((k^p:ℕ):ℝ)^e ≤ q) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ [NeZero n] (R : ℕ), R ≤ 200 →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (q : ℝ), feasible μ n R q → c'*(n:ℝ)^e ≤ q := by
  obtain ⟨K, bound⟩ := eventually_atTop.mp hard
  refine ⟨c / ((2:ℝ)^p)^e, by positivity, (max K 1)^p, ?_⟩
  intro n hn _ R hR Ω _ μ _ q run
  obtain ⟨k, hK, hk, small, big⟩ := PairPowerExtend.bracket hp hn
  let : NeZero (k^p) := ⟨(Nat.pow_pos hk).ne'⟩
  have run' : feasible μ (k^p) R q :=
    run.imp (PairPadTransfer.restrict small) (PairPadTransfer.restrict small)
  exact (PairPowerExtend.compare_cost he hc.le big).trans (bound k hK R hR μ q run')

#print axioms from_powers
end Paper01.PairUniformBase
