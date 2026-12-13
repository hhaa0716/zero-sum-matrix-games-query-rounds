import Q5TableLog
import Q5TablePower
import Q5TableRoot

namespace Review
open Real Filter Thin Complexity BinaryReduction.WholeWindow
noncomputable section
namespace Rows
variable {n : ℕ} {s α : ℝ}

/-- All five rows of Table 1. Every query upper bound is witnessed with
the listed number of batches and a pathwise budget. -/
theorem tableOne :
    (∀ s : ℝ, 0<s → s<1/2 →
      ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ D,
      (∀ t, (t = .gap ∨ t = .both) →
        c*(n*log (log n)) ≤ Thin.Q n D t s ∧
        Thin.Q n D t s ≤ (2*10^17/s^2)*(n*log (log n))) ∧
      ∃ R : ℕ, Exact n D s R ((2*10^17/s^2)*(n*log (log n))) ∧ (R:ℝ) ≤ (10:ℝ)^10/s) ∧
    (∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ D,
      Row n D (1/log n) c (n*(log n)^2*log (log n)) (log n)) ∧
    (∀ α : ℝ, 0<α → α<1/2 →
      ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ D,
      Row n D ((n:ℝ)^(-α)) c ((n:ℝ)^((1:ℝ)+2*α)*log n)
        ((n:ℝ)^(2*α/3)*log n)) ∧
    (∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ D,
      Row n D (√(log n/n)) c ((n:ℝ)^2*log (log n)/log n)
        ((n:ℝ)^((1:ℝ)/3)*(log n)^((2:ℝ)/3))) ∧
    (∀ C : ℝ, 0<C → ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ [NeZero n], ∀ D s, 0<s → s≤C/√(n:ℝ) →
      TwoSided n D s c ((n:ℝ)^2) ∧ Exact n D s 1 ((n:ℝ)^2)) :=
  ⟨fun _ hs ht => fixed_batches hs ht,logarithmic,fun _ ha hb => polynomial ha hb,
    squareRoot, fun _ hC => quadratic hC⟩

#print axioms tableOne
end Rows
end
end Review

