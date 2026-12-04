import PairSharperTransfer
import PairGeneralDeterministic
import PairSharperHardRisk

/-! Quantitative superlinear lower bound at the perfect power dimensions.
The threshold in the base is uniform in the solver, tape, budget, and cap. -/
namespace Paper01.PairSharperPointwise
open PairSharperScale PairSharperTransfer NearModel MeasureTheory Filter
open scoped Classical
noncomputable section
universe u

theorem certificates {N R B : ℕ} (hN : 2≤N) (hR : R≤200) : Certificates N R B hN := by
  let : NeZero (dimension N) := ⟨(dimension_pos hN).ne'⟩
  let : NeZero (colors N) := ⟨(colors_pos hN).ne'⟩
  obtain ⟨_,_,end_eq,_,hg,hgm,hmn,hu,hd,hfit⟩ := geometry hN
  have nested := PairSharperGeometry.nested hN
  have hut : 0<size N 99 := end_eq ▸ hu
  have hun := (nested 0 99 (by decide) le_rfl).trans_lt (PairSharperGeometry.core_lt hN)
  apply PairGeneralDeterministic.certificates (size N) (largeRows N) (smallRows N) R B
    (collision N B) hR (by omega) hd hg hgm hmn hut hun nested
  exact fun ask => PairSharperHardRisk.bad_cap hN ask B

/-- A single threshold works for *every* probability space and every
expected per-input budget at the given dimension, for either task. -/
theorem power_cost :
    ∃ M : ℕ, ∀ N ≥ M, ∀ (hn : 0<dimension N),
      letI : NeZero (dimension N) := ⟨hn.ne'⟩
      ∀ R ≤ 200, ∀ q : ℝ, 0≤q → ∀ {Ω : Type u} [MeasurableSpace Ω]
        (μ : Measure Ω) [IsProbabilityMeasure μ],
      (HasAlgorithm (n:=dimension N) μ .value (1/200) R q ∨
       HasAlgorithm (n:=dimension N) μ .gap (1/100) R q) →
       (dimension N:ℝ)^(1+1/990:ℝ)/100000 < q := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 budget_small
  refine ⟨M,?_⟩
  intro N hNM hn R hr q hq Ω _ μ _
  obtain ⟨hN,small⟩ := hM N hNM
  exact lower_of_certificates hN q hq small (certificates hN hr) μ

#print axioms certificates
#print axioms power_cost
end
end Paper01.PairSharperPointwise
