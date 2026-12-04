import FareyHardEndToEnd
import FirstReadNormalForm

/-! Bounded-denominator value estimation when a physical cell is charged
only on its first read in a run. The cost and success hypotheses concern
only promised inputs; both are transferred separately on each such input. -/
namespace Paper01.FareyHardCached
open Filter MeasureTheory Adaptive NearSimulation ValueQueryModel
open BinaryReduction.WholeWindow FirstReadNormalForm

universe u

theorem uniform (C : ℝ) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ D : ℕ, 3 ≤ D →
      (D : ℝ)^2 ≤ Real.log n / (8*Real.log (Real.log n)) →
      ∀ (class_ : InputClass) (R : ℕ) {Ω : Type u} [MeasurableSpace Ω]
        (μ : Measure Ω) [IsProbabilityMeasure μ]
        (ask : Ω → Rule (Cell n) ℚ) (out : Ω → Transcript (Cell n) ℚ → ℝ),
      (∀ A : MatrixInput n, Allowed class_ A →
        GapRationalReadout.BoundedFraction D (GapRationalProtocol.val A) →
        let cost := fun ω => (addresses (observe ask R A ω)).card
        let wins := {ω | |out ω (observe ask R A ω) - GapRationalProtocol.val A| ≤
            1/(2*Real.log n)}
        Measurable cost ∧ Integrable (fun ω => (cost ω : ℝ)) μ ∧
        (∫ ω, (cost ω : ℝ) ∂μ) ≤ C*n*(Real.log n)^3 ∧
        MeasurableSet wins ∧ (2/3 : ℝ) ≤ μ.real wins) →
      2*(D-1)^2 ≤ R := by
  filter_upwards [FareyHardEndToEnd.uniform.{u} C hC] with n lower
  intro _ D hD hsize class_ R Ω _ μ _ ask out perf
  obtain ⟨pay,read,same⟩ := FirstReadNormalForm.normalize ask out R
  apply lower D hD hsize class_ R μ pay read
  intro A allowed promised
  obtain ⟨hm,hi,hc,hw,hp⟩ := perf A allowed promised
  have cost (ω : Ω) :
      queryCount (observe pay R A ω) = (addresses (observe ask R A ω)).card :=
    (same ω (fun p => A p.1 p.2)).2
  have output (ω : Ω) : read ω (observe pay R A ω) = out ω (observe ask R A ω) :=
    (same ω (fun p => A p.1 p.2)).1
  exact ⟨by simpa only [cost] using hm, by simpa only [cost] using hi,
    by simpa only [cost] using hc, by simpa only [output] using hw,
    by simpa only [output] using hp⟩

#print axioms uniform
end Paper01.FareyHardCached
