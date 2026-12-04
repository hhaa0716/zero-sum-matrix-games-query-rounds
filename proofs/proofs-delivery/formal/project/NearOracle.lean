import NearAnswers

/-! Local comparison of each simulated reply with either genuine board.
The argument applies both just before a row is revealed and just before
its next column subset is revealed. -/
namespace Paper01.NearOracle

variable {n : ℕ}

theorem eq_of_safe (r : ℕ) (t : ℕ → ℕ) (row col : Equiv.Perm (Fin n))
    (strong : Bool) (m : ℕ) (hm : m < 2*r-1)
    (anti : ∀ a b, a ≤ b → b ≤ r → t b ≤ t a)
    (q : Fin n × Fin n) (safe : ¬ region r t row col m q) :
    sim r t row col m q = NearBoards.board r t row col strong q.1 q.2 := by
  let i := (row.symm q.1).val
  let j := (col.symm q.2).val
  rw [NearBoards.board_eq]
  change ¬ ((m+1)/2 ≤ i ∧ i < r ∧ j < t (m/2+1)) at safe
  change (if i < r ∧ 2*i ≤ m ∧ j < t i ∧ (m = 2*i ∨ t (i+1) ≤ j) then 1 else 0) =
    (if (i < r ∧ t (i+1) ≤ j ∧ j < t i) ∨ (strong = true ∧ i+1 = r ∧ j < t r)
     then (1 : ℚ) else 0)
  congr 1
  apply propext
  constructor
  · rintro ⟨hir,_,hj,current | complete⟩
    · refine Or.inl ⟨hir,?_,hj⟩
      by_contra! low
      have size : m/2+1 = i+1 := by omega
      exact safe ⟨by omega,hir,size.symm ▸ low⟩
    · exact Or.inl ⟨hir,complete,hj⟩
  · rintro (⟨hir,high,low⟩ | ⟨_,last,low⟩)
    · refine ⟨hir,?_,low,Or.inr high⟩
      by_contra! future
      have nested := anti (m/2+1) i (by omega) hir.le
      exact safe ⟨by omega,hir,low.trans_le nested⟩
    · have nested := anti (m/2+1) r (by omega) le_rfl
      exact (safe ⟨by omega,by omega,low.trans_le nested⟩).elim

#print axioms eq_of_safe
end Paper01.NearOracle
