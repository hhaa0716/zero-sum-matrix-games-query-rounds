import WholeModel

/-! A dimension-independent batch cap under a prescribed expected query budget.
The private probability space may depend on the dimension. -/
namespace BinaryReduction.ScannerWholeBridge
open MeasureTheory

def AtBudget (D : WholeWindow.InputClass) (t : WholeWindow.Task) (s : ℝ)
    (R : ℕ) (q : ℕ → ℝ) : Prop :=
  ∃ (Ω : ℕ → Type) (spaces : ∀ n, MeasurableSpace (Ω n)),
    letI := spaces
    ∃ (μ : (n : ℕ) → Measure (Ω n)), (∀ n, IsProbabilityMeasure (μ n)) ∧
      WholeWindow.Family μ D t s R q

theorem AtBudget.to_admissible {D : WholeWindow.InputClass} {t : WholeWindow.Task}
    {s : ℝ} {R : ℕ} {q : ℕ → ℝ} (h : AtBudget D t s R q)
    (hq : Paper01.NearModel.NearLinear q) : WholeWindow.Admissible D t s R := by
  obtain ⟨Ω, spaces, μ, hp, run⟩ := h
  exact ⟨Ω, spaces, μ, hp, q, hq, run⟩

end BinaryReduction.ScannerWholeBridge
