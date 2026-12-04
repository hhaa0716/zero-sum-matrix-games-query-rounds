import FrontWitness

/-! The block lower bound in the paper's original query model. -/
namespace Paper01.FrontMain
open MeasureTheory BinaryReduction.WholeWindow

/-- With a uniform batch cap and exponent slack below `1/L`, the solver
must use more than `h*L` batches at every precision strictly smaller than
the guaranteed value separation. A cofinal sequence of dimensions suffices. -/
theorem step_pos (h L : ℕ) (hh : 0<h) (hL : 0<L) (a s : ℝ) (ha : a<1/(L:ℝ))
    (hs : s<1/(2*(h:ℝ)*((h:ℝ)*L+1))) (t : Task) (usesValue : t=.value ∨ t=.both)
    (R : ℕ) (q : ℕ→ℝ) (hq : FrontBudget.ExponentBudget a q)
    {Ω : ℕ→Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] (runs : Family μ .rational t s R q) : h*L < R := by
  apply FrontMainCore.step h L hL a s ha hs t usesValue R q hq μ runs
  intro hR m hm
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
  exact FrontWitness.hard h l m R hh hm hR

theorem step (h L : ℕ) (hh : 0<h) (hL : 2≤L) (a s : ℝ) (ha : a<1/(L:ℝ))
    (hs : s<1/(2*(h:ℝ)*((h:ℝ)*L+1))) (t : Task) (usesValue : t=.value ∨ t=.both)
    (R : ℕ) (q : ℕ→ℝ) (hq : FrontBudget.ExponentBudget a q)
    {Ω : ℕ→Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] (runs : Family μ .rational t s R q) : h*L < R :=
  step_pos h L hh (by omega) a s ha hs t usesValue R q hq μ runs

#print axioms step
end Paper01.FrontMain
