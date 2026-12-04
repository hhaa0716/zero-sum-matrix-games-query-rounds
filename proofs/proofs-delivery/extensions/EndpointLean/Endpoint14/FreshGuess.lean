import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! Finite counting with two fresh coordinates, conditional on an arbitrary
revealed prefix. Each address is fixed before the two coordinates, while
the number and contents of the queries may depend on that prefix. -/
namespace Endpoint14.FreshGuess

open scoped BigOperators

/-- Pointwise-in-prefix counting. The remaining independent coordinates W
may influence whether a guess produces a real discrepancy. A discrepancy
can occur only in its single row-by-letter cylinder. -/
theorem one {P R M W : Type} [Fintype R] [Fintype M] [Fintype W]
    (p : P) (row : P → R) (letter : P → M) (event : P → R → M → W → Prop)
    [∀ r m w, Decidable (event p r m w)]
    (requires : ∀ r m w, event p r m w → r = row p ∧ m = letter p) :
    (∑ r : R, ∑ m : M, ∑ w : W, if event p r m w then 1 else 0) ≤ Fintype.card W := by
  classical
  calc
    _ ≤ ∑ r : R, ∑ m : M, ∑ _ : W,
        if r = row p then (if m = letter p then 1 else 0) else (0 : ℕ) := by
      apply Finset.sum_le_sum
      intro r _
      apply Finset.sum_le_sum
      intro m _
      apply Finset.sum_le_sum
      intro w _
      by_cases h : event p r m w
      · obtain ⟨hr,hm⟩ := requires _ _ _ h
        rw [if_pos h, if_pos hr, if_pos hm]
      · simp [h]
    _ = _ := by simp [Finset.sum_ite_irrel]

/-- A whole batch may depend upon the prefix. For a time step whose other
independent coordinates have been fixed, union over just the requested
slots. No conditioning on previous agreement is introduced. -/
theorem batch {P R M W : Type} [Fintype R] [Fintype M] [Fintype W]
    (p : P) (slots : P → ℕ) (row : (z : P) → Fin (slots z) → R)
    (letter : (z : P) → Fin (slots z) → M)
    (event : (z : P) → Fin (slots z) → R → M → W → Prop)
    [∀ k r m w, Decidable (event p k r m w)]
    (requires : ∀ k r m w, event p k r m w → r = row p k ∧ m = letter p k) :
    (∑ r : R, ∑ m : M, ∑ w : W, if ∃ k, event p k r m w then 1 else 0)
      ≤ slots p * Fintype.card W := by
  classical
  calc
    _ ≤ ∑ r : R, ∑ m : M, ∑ w : W, ∑ k : Fin (slots p),
        if event p k r m w then 1 else (0 : ℕ) := by
      apply Finset.sum_le_sum
      intro r _
      apply Finset.sum_le_sum
      intro m _
      apply Finset.sum_le_sum
      intro w _
      by_cases h : ∃ k, event p k r m w
      · rw [if_pos h]
        obtain ⟨k,hk⟩ := h
        have u := Finset.single_le_sum (f := fun k => if event p k r m w then 1 else (0 : ℕ))
          (fun k _ => Nat.zero_le _) (Finset.mem_univ k)
        simpa [hk] using u
      · simp [h]
    _ = ∑ k : Fin (slots p), ∑ r : R, ∑ m : M, ∑ w : W,
        if event p k r m w then 1 else (0 : ℕ) := by
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.sum_comm]
    _ ≤ ∑ _ : Fin (slots p), Fintype.card W := by
      apply Finset.sum_le_sum
      intro k _
      exact one () (fun _ => row p k) (fun _ => letter p k)
        (fun _ => event p k) (requires k)
    _ = _ := by simp

/-- Every query can target a different pair of unexposed coordinates.
Reindex the *same* finite continuation space separately for each slot.
The conclusion makes no independence assumption between queried events. -/
theorem varying_coordinates {K R M W Ω : Type} [Fintype K] [Fintype R] [Fintype M]
    [Fintype W] [Fintype Ω] (coords : K → (R × M × W ≃ Ω))
    (row : K → R) (letter : K → M) (hit : K → Ω → Prop) [∀ k ω, Decidable (hit k ω)]
    (requires : ∀ k r m w, hit k (coords k (r,m,w)) → r = row k ∧ m = letter k) :
    (∑ ω : Ω, if ∃ k, hit k ω then 1 else 0) ≤ Fintype.card K * Fintype.card W := by
  classical
  calc
    _ ≤ ∑ ω : Ω, ∑ k : K, if hit k ω then 1 else (0 : ℕ) := by
      apply Finset.sum_le_sum
      intro ω _
      by_cases h : ∃ k, hit k ω
      · rw [if_pos h]
        obtain ⟨k,hk⟩ := h
        simpa [hk] using Finset.single_le_sum
          (f := fun k => if hit k ω then 1 else (0 : ℕ)) (fun j _ => Nat.zero_le _)
          (Finset.mem_univ k)
      · simp [h]
    _ = ∑ k : K, ∑ ω : Ω, if hit k ω then 1 else (0 : ℕ) := Finset.sum_comm
    _ ≤ ∑ _ : K, Fintype.card W := by
      apply Finset.sum_le_sum
      intro k _
      calc
        _ = ∑ z : R × M × W, if hit k (coords k z) then 1 else (0 : ℕ) :=
          ((coords k).sum_comp (fun ω => if hit k ω then 1 else (0 : ℕ))).symm
        _ ≤ _ := by
          simp only [Fintype.sum_prod_type]
          exact one k row letter (fun k r m w => hit k (coords k (r,m,w))) (requires k)
    _ = _ := by simp

end Endpoint14.FreshGuess
