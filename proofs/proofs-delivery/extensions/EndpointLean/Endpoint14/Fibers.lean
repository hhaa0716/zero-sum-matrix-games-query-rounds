import Endpoint14.Weights
import Endpoint14.Phase

namespace Endpoint14.Fibers

open HiddenPath Weights Phase

noncomputable def uniform (K : Type) [Fintype K] [Nonempty K] : Strategy K where
  weight _ := 1 / Fintype.card K
  nonneg _ := by positivity
  total := by simp [Fintype.card_ne_zero]

noncomputable def board {K I J : Type} (row : K ↪ I) (label : J → K) (i : I) (j : J) :
    Entry := by
  classical
  exact if row (label j) = i then .pos else .zero

/-- All nonempty column fibers get equal probability; the row labels
and an arbitrary (possibly highly unbalanced) surjection from columns
may be chosen secretly. This theorem uses their existence only for the
value certificate, never as information available to the algorithm. -/
theorem value {K I J : Type} [Fintype K] [Fintype I] [Fintype J] [Nonempty K]
    (row : K ↪ I) (label : J → K) (surj : Function.Surjective label) :
    HasValue (fun i j => (board row label i j).pay) (1 / Fintype.card K) := by
  classical
  let repr := Function.surjInv surj
  have right : ∀ k, label (repr k) = k := Function.rightInverse_surjInv surj
  have pay (i : I) (j : J) : (board row label i j).pay =
      if row (label j) = i then 1 else 0 := by
    by_cases h : row (label j) = i <;> simp [board, h, Entry.pay]
  refine ⟨push (uniform K) row, push (uniform K) repr, ?_, ?_⟩
  · intro j
    rw [payoff_push]
    simp [payoff, pay, uniform, mul_ite, row.injective.eq_iff]
  · intro i
    rw [payoff_push]
    by_cases hi : i ∈ Set.range row
    · obtain ⟨k,rfl⟩ := hi
      simp [payoff, pay, right, uniform, mul_ite, row.injective.eq_iff]
    · have nop (k : K) : row k ≠ i := fun h => hi ⟨k,h⟩
      simp [payoff, pay, right, nop]

theorem encoded {K I J : Type} [Fintype K] [Fintype I] [Fintype J] [Nonempty K]
    (row : K ↪ I) (label : J → K) (surj : Function.Surjective label) :
    HasValue (binaryBoard (board row label)) ((1 + 1 / Fintype.card K) / 2) :=
  binary_value _ (value row label surj)

/-- The two actual encoded function tables with t and 2t occupied rows
are separated by 1/(4t), irrespective of all fiber sizes. -/
theorem paired_values {I J : Type} [Fintype I] [Fintype J] (t : ℕ) (ht : 0 < t)
    (single : Fin t ↪ I) (double : Fin (2*t) ↪ I)
    (f : J → Fin t) (g : J → Fin (2*t)) (hf : Function.Surjective f)
    (hg : Function.Surjective g) :
    HasValue (binaryBoard (board single f)) ((1 + 1/(t:ℚ))/2) ∧
    HasValue (binaryBoard (board double g)) ((1 + 1/(2*(t:ℚ)))/2) ∧
    ((1+1/(t:ℚ))/2) - ((1+1/(2*(t:ℚ)))/2) = 1/(4*(t:ℚ)) := by
  let _ : NeZero t := ⟨ht.ne'⟩
  let _ : NeZero (2*t) := ⟨by omega⟩
  have pos : (t : ℚ) ≠ 0 := by exact_mod_cast ht.ne'
  refine ⟨by simpa using encoded single f hf, by simpa using encoded double g hg, ?_⟩
  field_simp
  ring

end Endpoint14.Fibers
