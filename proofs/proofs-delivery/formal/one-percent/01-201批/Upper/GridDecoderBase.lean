import Mathlib.Tactic

/-! The candidates available from a finite record of restricted values.
For rational inputs the feasible values form a rational closed interval
(the projection of a bounded linear program). The promise is a finite
union of closed intervals and points. Its intersection with that interval
has computable extremal values by rational linear programming. -/
namespace BinaryReduction.GridDecoder

open Finset
noncomputable section

/-- Only the interior grid points need isolation. -/
def Promised (k : ℕ) (η z : ℝ) : Prop :=
  ∀ j : ℕ, 0 < j → j < k → z=(j:ℝ)/k ∨ η ≤ |z-(j:ℝ)/k|

def Feasible {k : ℕ} (w : Fin (k+1) → ℝ) (δ z : ℝ) : Prop :=
  z ∈ Set.Icc (0:ℝ) 1 ∧ ∃ α β : Fin (k+1) → ℝ,
    (∀ t, α t ∈ Set.Icc 0 1) ∧ (∀ t, β t ∈ Set.Icc 0 1) ∧
    (∑ t, α t) ≤ 1 ∧ (∑ t, β t) ≤ 1 ∧
    (∀ t, z ≤ w t + δ + (1-w t)*α t) ∧ (∀ t, w t - δ - w t*β t ≤ z)

def candidates {k : ℕ} (w : Fin (k+1) → ℝ) (δ η : ℝ) : Set ℝ :=
  {z | Feasible w δ z ∧ Promised k η z}

def decode {k : ℕ} (w : Fin (k+1) → ℝ) (δ η : ℝ) : ℝ :=
  (sInf (candidates w δ η) + sSup (candidates w δ η)) / 2

/-- Midpoint guarantee from pairwise diameter; no continuity assumptions
are needed, including for the end points of a nonconvex promise. -/
theorem midpoint_safe {C : Set ℝ} {v e : ℝ} (hv : v ∈ C)
    (bounded : C ⊆ Set.Icc 0 1)
    (diam : ∀ l ∈ C, ∀ u ∈ C, u-l ≤ e) :
    |(sInf C+sSup C)/2-v| ≤ e/2 := by
  have h₀ : BddBelow C := ⟨0,fun _ h => (bounded h).1⟩
  have h₁ : BddAbove C := ⟨1,fun _ h => (bounded h).2⟩
  have bv₀ := csInf_le h₀ hv
  have bv₁ := le_csSup h₁ hv
  have d : sSup C - e ≤ sInf C := by
    apply le_csInf ⟨v,hv⟩
    intro l hl
    have ub : sSup C ≤ l+e := by
      apply csSup_le ⟨v,hv⟩
      intro u hu
      linarith [diam l hl u hu]
    linarith
  rw [abs_le]
  constructor <;> linarith

#print axioms midpoint_safe
end
end BinaryReduction.GridDecoder
