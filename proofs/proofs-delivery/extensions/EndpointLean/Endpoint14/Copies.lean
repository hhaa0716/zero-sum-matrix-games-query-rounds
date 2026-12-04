import HiddenPathValues

/-! Duplicating actions, including the odd-order padding used after binary
expansion, preserves the exact saddle certificates. -/
namespace Endpoint14.Copies

open HiddenPath

def repeatActions {I J I' J' : Type} (A : I → J → ℚ)
    (row : I' → I) (col : J' → J) (i : I ⊕ I') (j : J ⊕ J') : ℚ :=
  A (Sum.elim id row i) (Sum.elim id col j)

def retain {I : Type} (I' : Type) [Fintype I] [Fintype I'] (p : Strategy I) :
    Strategy (I ⊕ I') where
  weight := Sum.elim p.weight (fun _ => 0)
  nonneg := by rintro (i|i); exact p.nonneg i; exact le_rfl
  total := by simpa [Fintype.sum_sum_type] using p.total

theorem repeated_value {I J I' J' : Type} [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
    (A : I → J → ℚ) (row : I' → I) (col : J' → J) {v : ℚ} (hv : HasValue A v) :
    HasValue (repeatActions A row col) v := by
  obtain ⟨p,q,hp,hq⟩ := hv
  refine ⟨retain I' p, retain J' q, ?_, ?_⟩
  · intro j
    simpa [repeatActions, retain, payoff, Fintype.sum_sum_type] using hp (Sum.elim id col j)
  · intro i
    simpa [repeatActions, retain, payoff, Fintype.sum_sum_type] using hq (Sum.elim id row i)

/-- Duplicating a row on which the table agrees with the public background
does not introduce a fourth disagreement in any column. Columns may be
duplicated freely. -/
theorem repeated_column_flips {I J I' J' : Type} [Fintype I] [Fintype I']
    (A K : I → J → ℚ) (row : I' → I) (col : J' → J)
    (background : ∀ r j, A (row r) j = K (row r) j) (j : J ⊕ J') :
    (∑ i : I ⊕ I', if repeatActions A row col i j ≠ repeatActions K row col i j
      then 1 else 0) =
      ∑ i : I, if A i (Sum.elim id col j) ≠ K i (Sum.elim id col j) then 1 else (0 : ℕ) := by
  simp [Fintype.sum_sum_type, repeatActions, background, ite_not]
  apply Finset.sum_congr rfl
  intro i _
  by_cases e : A i (Sum.elim id col j) = K i (Sum.elim id col j) <;> simp [e]

end Endpoint14.Copies
