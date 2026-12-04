import RankCheck.Pivot

/-! Extraction of a nonsingular minor of any prescribed order through the
Schur-complement identity already used for exact-rank interpolation. -/

namespace RankCheck.Minors

open Matrix RankCheck.Pivot

variable {F U V : Type*} [Field F] [Fintype V]

/-- Over an arbitrary field, every order up to the rank occurs as the order
of a nonsingular minor. The row and column labels need no prescribed order. -/
theorem exists_nonsingular_minor (A : Matrix U V F) {k : ℕ} (h : k ≤ A.rank) :
    ∃ (rows : Fin k → U) (cols : Fin k → V), (A.submatrix rows cols).det ≠ 0 := by
  classical
  induction k with
  | zero =>
    exact ⟨Fin.elim0, Fin.elim0, by rw [Matrix.det_isEmpty]; exact one_ne_zero⟩
  | succ k ih =>
    obtain ⟨rows, cols, hw⟩ := ih (Nat.le_of_succ_le h)
    have hs : ∃ i j, A i j ≠ prediction A rows cols i j := by
      by_contra! hn
      have he : A = prediction A rows cols := Matrix.ext hn
      have hr := rank_prediction_le A rows cols
      rw [← he, Fintype.card_fin] at hr
      exact (Nat.not_succ_le_self k) (h.trans hr)
    obtain ⟨i, j, hij⟩ := hs
    let e : Fin (k + 1) ≃ Fin k ⊕ Unit := Fintype.equivOfCardEq (by simp)
    exact ⟨_, _, witness_grows_minor_reindex e A rows cols hw i j hij⟩

omit [Fintype V] in
/-- The labels delivered by a nonzero minor are distinct on both axes. -/
theorem injective_labels {k : ℕ} (A : Matrix U V F) (rows : Fin k → U) (cols : Fin k → V)
    (hw : (A.submatrix rows cols).det ≠ 0) :
    Function.Injective rows ∧ Function.Injective cols := by
  constructor
  · intro i j h
    by_contra hij
    apply hw
    apply Matrix.det_zero_of_row_eq hij
    ext t
    change A (rows i) (cols t) = A (rows j) (cols t)
    rw [h]
  · intro i j h
    by_contra hij
    apply hw
    apply Matrix.det_zero_of_column_eq hij
    intro t
    change A (rows t) (cols i) = A (rows t) (cols j)
    rw [h]

/-- Vanishing of all minors of a single order gives a strict rank bound. -/
theorem rank_lt_of_minors_zero (A : Matrix U V F) {k : ℕ}
    (hz : ∀ (rows : Fin k → U) (cols : Fin k → V), (A.submatrix rows cols).det = 0) :
    A.rank < k := by
  by_contra! h
  obtain ⟨rows, cols, hw⟩ := exists_nonsingular_minor A h
  exact hw (hz rows cols)

end RankCheck.Minors
