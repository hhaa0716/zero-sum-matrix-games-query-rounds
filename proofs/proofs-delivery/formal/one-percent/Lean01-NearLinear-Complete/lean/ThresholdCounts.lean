import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic

/-! The number of strict upper level sets of a finite score vector.
Ties can reduce the number of different sets. -/
namespace Paper01.Full.ThresholdCounts

open Finset
open scoped Classical
variable {I : Type*} [Fintype I]

noncomputable def level (f : I → ℝ) (t : ℝ) : Finset I :=
  univ.filter (fun i => t < f i)

noncomputable def levels (f : I → ℝ) : Finset (Finset I) :=
  univ.powerset.filter (fun S => ∃ t, S = level f t)

theorem antitone (f : I → ℝ) {a b : ℝ} (h : a ≤ b) : level f b ⊆ level f a := by
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, h.trans_lt (mem_filter.mp hi).2⟩

/-- Levels form a chain. Their cardinalities identify them uniquely and
lie between zero and the number of columns, inclusive. -/
theorem at_most (f : I → ℝ) : (levels f).card ≤ Fintype.card I + 1 := by
  classical
  rw [← card_range (Fintype.card I+1)]
  apply card_le_card_of_injOn (fun S => S.card)
  · intro S _
    exact mem_range.mpr (Nat.lt_succ_of_le (card_le_univ S))
  · intro S hS T hT he
    obtain ⟨a,rfl⟩ := (mem_filter.mp (show S ∈ levels f from hS)).2
    obtain ⟨b,rfl⟩ := (mem_filter.mp (show T ∈ levels f from hT)).2
    rcases le_total a b with h | h
    · exact (eq_of_subset_of_card_le (antitone f h) he.le).symm
    · exact eq_of_subset_of_card_le (antitone f h) he.ge

theorem constant_levels (v : ℝ) : (levels (fun _ : I => v)).card ≤ 2 := by
  classical
  have subsets : levels (fun _ : I => v) ⊆ {∅,univ} := by
    intro S hS
    obtain ⟨t,rfl⟩ := (mem_filter.mp hS).2
    by_cases h : t < v <;> simp [level,h]
  exact (card_le_card subsets).trans (card_le_two)

#print axioms at_most
#print axioms constant_levels
end Paper01.Full.ThresholdCounts
