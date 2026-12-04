import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! Section 10. A pair of permutations encodes the hidden row labels and
nested hidden column prefixes. Both permutations send canonical ranks to
physical labels; the final hidden column has rank zero. -/

namespace Paper01.NearBoards

variable {n : ℕ}

structure Thresholds (n r : ℕ) (t : ℕ → ℕ) : Prop where
  positive : 0 < r
  fit : r ≤ n
  start : t 0 = n
  last : t r = 1
  drop : ∀ a < r, t (a+1) < t a

theorem Thresholds.mono {r : ℕ} {t : ℕ → ℕ} (h : Thresholds n r t)
    {a b : ℕ} (ab : a ≤ b) (br : b ≤ r) : t b ≤ t a := by
  induction b with
  | zero =>
    have e : a=0 := by omega
    simp [e]
  | succ b ih =>
    by_cases eq : a = b+1
    · simp [eq]
    · exact (h.drop b (by omega)).le.trans (ih (by omega) (by omega))

theorem Thresholds.layer {r : ℕ} {t : ℕ → ℕ} (h : Thresholds n r t)
    {q : ℕ} (hq : t r ≤ q) (hn : q < n) :
    ∃ a : Fin r, t (a.val+1) ≤ q ∧ q < t a.val := by
  have find (z : ℕ) (le : t z ≤ q) : ∃ a < z, t (a+1) ≤ q ∧ q < t a := by
    induction z with
    | zero => rw [h.start] at le; omega
    | succ z ih =>
      by_cases low : t z ≤ q
      · obtain ⟨a,ha,u,l⟩ := ih low
        exact ⟨a,by omega,u,l⟩
      · exact ⟨z,by omega,le,by omega⟩
  obtain ⟨a,ha,lo,up⟩ := find r hq
  exact ⟨⟨a,ha⟩,lo,up⟩

def terminal {r : ℕ} {t : ℕ → ℕ} (h : Thresholds n r t) (col : Equiv.Perm (Fin n)) : Fin n :=
  col ⟨0,h.positive.trans_le h.fit⟩

def board (r : ℕ) (t : ℕ → ℕ) (row col : Equiv.Perm (Fin n)) (strong : Bool)
    (i j : Fin n) : ℚ :=
  if (∃ a : Fin r, (row.symm i).val = a.val ∧ t (a.val+1) ≤ (col.symm j).val ∧
      (col.symm j).val < t a.val) ∨
      (strong = true ∧ (row.symm i).val+1 = r ∧ (col.symm j).val < t r) then 1 else 0

theorem binary (r : ℕ) (t : ℕ → ℕ) (row col : Equiv.Perm (Fin n)) (s : Bool)
    (i j : Fin n) : board r t row col s i j = 0 ∨ board r t row col s i j = 1 := by
  unfold board; split <;> simp

theorem unit (r : ℕ) (t : ℕ → ℕ) (row col : Equiv.Perm (Fin n)) (s : Bool)
    (i j : Fin n) : board r t row col s i j ∈ Set.Icc (0:ℚ) 1 := by
  rcases binary r t row col s i j with h | h <;> simp [h]

theorem board_eq (r : ℕ) (t : ℕ → ℕ) (row col : Equiv.Perm (Fin n)) (s : Bool)
    (i j : Fin n) : board r t row col s i j =
      if ((row.symm i).val < r ∧ t ((row.symm i).val+1) ≤ (col.symm j).val ∧
          (col.symm j).val < t (row.symm i).val) ∨
         (s = true ∧ (row.symm i).val+1 = r ∧ (col.symm j).val < t r) then 1 else 0 := by
  unfold board
  congr 1
  apply propext
  apply or_congr_left
  constructor
  · rintro ⟨a, e, h1, h2⟩
    rw [e]
    exact ⟨a.isLt,h1,h2⟩
  · rintro ⟨h0,h1,h2⟩
    exact ⟨⟨_,h0⟩,rfl,h1,h2⟩

end Paper01.NearBoards
