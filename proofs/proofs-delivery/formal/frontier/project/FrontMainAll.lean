import FrontMain
import FrontSearchWitness

/-! The same batch bound for value, strategies, or joint output. -/
namespace Paper01.FrontMain
open MeasureTheory BinaryReduction.WholeWindow

theorem step_all (h L : ℕ) (hh : 0<h) (hL : 2≤L) (a s : ℝ) (ha : a<1/(L:ℝ))
    (hs : s<1/(2*(h:ℝ)*((h:ℝ)*L+1))) (t : Task)
    (R : ℕ) (q : ℕ→ℝ) (hq : FrontBudget.ExponentBudget a q)
    {Ω : ℕ→Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] (runs : Family μ .rational t s R q) : h*L < R := by
  cases t with
  | value => exact step h L hh hL a s ha hs .value (Or.inl rfl) R q hq μ runs
  | gap => exact FrontSearchWitness.step h L hh hL a s ha hs R q hq μ runs
  | both => exact step h L hh hL a s ha hs .both (Or.inr rfl) R q hq μ runs

theorem step_all_pos (h L : ℕ) (hh : 0<h) (hL : 0<L) (a s : ℝ) (ha : a<1/(L:ℝ))
    (hs : s<1/(2*(h:ℝ)*((h:ℝ)*L+1))) (t : Task)
    (R : ℕ) (q : ℕ→ℝ) (hq : FrontBudget.ExponentBudget a q)
    {Ω : ℕ→Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] (runs : Family μ .rational t s R q) : h*L < R := by
  cases t with
  | value => exact step_pos h L hh hL a s ha hs .value (Or.inl rfl) R q hq μ runs
  | gap => exact FrontSearchWitness.step_pos h L hh hL a s ha hs R q hq μ runs
  | both => exact step_pos h L hh hL a s ha hs .both (Or.inr rfl) R q hq μ runs

#print axioms step_all
end Paper01.FrontMain
