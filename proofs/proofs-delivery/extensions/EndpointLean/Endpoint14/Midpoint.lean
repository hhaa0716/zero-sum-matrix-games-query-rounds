import Endpoint14.Density
import AdaptiveTranscript
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

namespace Endpoint14.Midpoint

open HiddenPath Paper01.Adaptive MeasureTheory

/-- Original adaptive transcript interface. The rule and decoder are chosen
before the matrix, for any private-tape probability distribution. The only
promise is the announced interval of row/column means. -/
theorem public_density_algorithm {Ω I J : Type} [MeasurableSpace Ω]
    [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (lo hi : ℚ) (ε : ℝ) (width : (hi : ℝ) - lo ≤ 2 * ε) :
    ∃ (ask : Ω → Rule (I × J) ℚ) (out : Ω → Transcript (I × J) ℚ → ℝ),
      ∀ (A : I → J → ℚ), (∀ j, lo ≤ Density.avg (fun i => A i j)) →
        (∀ i, Density.avg (A i) ≤ hi) →
        (∀ ω, queryCount (run (ask ω) (fun _ ij => A ij.1 ij.2) 0) = 0) ∧
        (∀ v : ℚ, HasValue A v →
          μ.real {ω | |out ω (run (ask ω) (fun _ ij => A ij.1 ij.2) 0) - (v:ℝ)| ≤ ε} = 1) := by
  refine ⟨fun _ _ _ => [], fun _ _ => ((lo : ℝ) + hi) / 2, ?_⟩
  intro A hl hu
  refine ⟨fun _ => rfl, ?_⟩
  intro v cert
  obtain ⟨hlv,hvu⟩ := Density.value_enclosed A cert hl hu
  have b : |((lo : ℝ) + hi) / 2 - (v:ℝ)| ≤ ε := by
    have L : (lo : ℝ) ≤ v := by exact_mod_cast hlv
    have U : (v : ℝ) ≤ hi := by exact_mod_cast hvu
    rw [abs_le]
    constructor <;> linarith
  simp [b]

end Endpoint14.Midpoint
