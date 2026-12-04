import GroupedEarlyExit
import GroupedPathQueries

/-! Prefix of the three-batch survey/column/empirical trace consumed by
early stopping. An infeasible known-row LP consumes only the first group
survey of its round. The count-H test uses all three batches. -/

namespace Paper01.Upper.GroupedEarlyExit

open Finset DenseStage GroupedTrial
open scoped Classical
noncomputable section

variable {n N k : ℕ} [NeZero n]

omit [NeZero n] in
/-- Subsequent path records cannot alter either stopping test or the row
certificate available when a previously visited known-row LP was empty. -/
theorem past_decision {H' : ℕ} (A : Matrix n) (st : GroupedPrefix.State n N k)
    (T H : ℕ) (v δ : ℝ) (L t j : ℕ) (hj : j<t) (z : GroupedPrefix.Atom n N k H') :
    let st' := GroupedPrefix.update t st z
    let B' := rows st'.tape st'.draws T j
    let B := rows st.tape st.draws T j
    (RestrictedSolve.feasible A B' v = RestrictedSolve.feasible A B v) ∧
      (Safe A st' T H v δ L (j+1) ↔ Safe A st T H v δ L (j+1)) ∧
      RowSelector.rowPick A B' v = RowSelector.rowPick A B v := by
  dsimp only
  rw [GroupedPrefix.rows_before st T t z hj]
  refine ⟨rfl,?_,rfl⟩
  unfold Safe
  apply forall_congr'
  intro i
  rw [GroupedPrefix.tally_before _ (marks (data A st.tape st.draws T v δ L) v δ) (j+1)
    (fun u hu => by simp only [marks,GroupedPrefix.data_before A st T v δ L t z (by omega : u<t)]) i]

def issued (A : Matrix n) (st : GroupedPrefix.State n N k) (T H : ℕ) (v δ : ℝ) (L : ℕ) :
    ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel+1, t =>
    if (RestrictedSolve.feasible A (rows st.tape st.draws T t) v).Nonempty then
      if Safe A st T H v δ L (t+1) then 3 + issued A st T H v δ L fuel (t+1) else 3
    else 1

omit [NeZero n] in
theorem issued_le (A : Matrix n) (st : GroupedPrefix.State n N k) (T H : ℕ)
    (v δ : ℝ) (L fuel t : ℕ) : issued A st T H v δ L fuel t ≤ 3*fuel := by
  induction fuel generalizing t with
  | zero => simp [issued]
  | succ fuel ih =>
    have h := ih (t+1)
    simp only [issued]
    split_ifs <;> omega

def pathTrace (A : Matrix n) (T H R : ℕ) (v δ : ℝ) (L : ℕ)
    (base : GroupedPrefix.State n N k) (w : Fin T → GroupedKernel.Outcome n H N k) :
    List (GroupedPathQueries.Batch n) :=
  let run := GroupedPathQueries.instrument A T H R v δ L T 0 base w
  run.2.take (issued A run.1 T H v δ L T 0)

omit [NeZero n] in
theorem pathTrace_cost (A : Matrix n) (T H R : ℕ) (v δ : ℝ) (L : ℕ)
    (base : GroupedPrefix.State n N k) (w : Fin T → GroupedKernel.Outcome n H N k) :
    let qs := pathTrace A T H R v δ L base w
    qs.length ≤ 3*T ∧ (qs.map card).sum ≤ T*(n*(H*R + N + 2*(k+1))) := by
  let run := GroupedPathQueries.instrument A T H R v δ L T 0 base w
  let size := issued A run.1 T H v δ L T 0
  have hcost := GroupedPathQueries.instrument_cost A T H R v δ L T 0 base w
  have all := List.take_append_drop size run.2
  have eq : ((run.2.take size).map card).sum + ((run.2.drop size).map card).sum =
      (run.2.map card).sum := by
    rw [← List.sum_append, ← List.map_append, all]
  change (run.2.take size).length ≤ 3*T ∧ ((run.2.take size).map card).sum ≤ _
  constructor
  · exact (List.length_take_le size run.2).trans (issued_le A run.1 T H v δ L T 0)
  · calc
      _ ≤ ((run.2.take size).map card).sum + ((run.2.drop size).map card).sum := by omega
      _ = (run.2.map card).sum := eq
      _ ≤ _ := hcost.2

#print axioms pathTrace_cost
end
end Paper01.Upper.GroupedEarlyExit
