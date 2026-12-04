import FrontBudget
import WholeWindow

/-! Work-exponent feasibility in the paper's original private-coin model. -/
namespace Paper01.FrontRates
open BinaryReduction.WholeWindow MeasureTheory Filter
open scoped Topology
universe u

/-- A batch cap common to all dimensions at fixed accuracy and exponent.
Each dimension has its own arbitrary private probability space and rule. -/
def Feasible (t : Task) (a s : ℝ) (R : ℕ) : Prop :=
  ∃ (Ω : ℕ → Type u) (spaces : ∀ n, MeasurableSpace (Ω n)),
    letI := spaces
    ∃ (μ : (n : ℕ) → Measure (Ω n)), (∀ n, IsProbabilityMeasure (μ n)) ∧
      ∃ q : ℕ → ℝ, FrontBudget.ExponentBudget a q ∧ Family μ .rational t s R q

/-- The same private rule meets a weaker exponent allowance. -/
theorem feasible_mono (t : Task) {a b s : ℝ} {R : ℕ} (hab : a ≤ b)
    (run : Feasible.{u} t a s R) : Feasible.{u} t b s R := by
  obtain ⟨Ω, spaces, μ, hp, q, budget, family⟩ := run
  refine ⟨Ω, spaces, μ, hp, q, ?_, family⟩
  intro δ hδ
  have scaled := budget (b-a+δ) (by linarith)
  simpa only [show 1+a+(b-a+δ)=1+b+δ by ring] using scaled

/-- The exponent and the algorithm may vary with s. The constant in the
square-root batch cap must be uniform as s decreases to zero. -/
def SquareRootPossible (t : Task) (a : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0<C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ R : ℕ,
    (R:ℝ) ≤ C/Real.sqrt s ∧ Feasible.{u} t (a s) s R

end Paper01.FrontRates
