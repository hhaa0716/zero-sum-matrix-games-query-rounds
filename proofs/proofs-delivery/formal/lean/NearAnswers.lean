import NearBoards

/-! Simulator for the nested hidden-column matrices in Section 10.
A batch is indexed from zero. On batch 2a the new row a is reported as
one on the full current column set. From batch 2a+1 onward its answer
uses the completed difference of two consecutive column sets. -/
namespace Paper01.NearOracle
variable {n : ℕ}

def sim (r : ℕ) (t : ℕ → ℕ) (row col : Equiv.Perm (Fin n))
    (m : ℕ) (q : Fin n × Fin n) : ℚ :=
  let ri := (row.symm q.1).val
  let ci := (col.symm q.2).val
  if ri < r ∧ 2*ri ≤ m ∧ ci < t ri ∧ (m = 2*ri ∨ t (ri+1) ≤ ci) then 1 else 0

/-- A query in this region selects both a row unknown at the start of
this batch and a column in the next hidden subset. -/
def region (r : ℕ) (t : ℕ → ℕ) (row col : Equiv.Perm (Fin n))
    (m : ℕ) (q : Fin n × Fin n) : Prop :=
  let ri := (row.symm q.1).val
  let ci := (col.symm q.2).val
  (m+1)/2 ≤ ri ∧ ri < r ∧ ci < t (m/2+1)

end Paper01.NearOracle
