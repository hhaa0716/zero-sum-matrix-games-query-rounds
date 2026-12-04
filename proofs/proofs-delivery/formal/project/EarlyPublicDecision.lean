import EarlyPublicRaw

/-! The observable stage runs only as far as its first stopping condition.
Its answer and its actual list of issued batches agree with truncation of
the full probability path for each private tape. -/
namespace Paper01.Upper.EarlyPublicDecision
open DenseStage GroupedEarlyExit GroupedRoundQueries DensePairCausal
open scoped Classical
noncomputable section
variable {n N k : ℕ} [NeZero n]

def exec (A : Matrix n) (T H R : ℕ) (v δ : ℝ) (L : ℕ) :
    (fuel : ℕ) → ℕ → GroupedPrefix.State n N k →
      (Fin fuel → GroupedPrivateAtom.Seeds) → DensePairCausal.Outcome n
  | 0, _, st, _ => (GroupedStageAnswer.pathReply A st.tape st.draws v δ L T, [])
  | fuel+1, t, st, z =>
    let w := GroupedPrivateTrial.sample A T H R v δ L t st (z 0)
    let G := GroupedTransition.groupMap A T H v δ L st t
    let B := GroupedTransition.rowsAfter A T H R v δ L st t w.1
    let st' := GroupedTransition.advance A T H R v δ L st t w
    prepend (survey G R w.1)
      (if (RestrictedSolve.feasible A B v).Nonempty then
        prepend (cover w.2.1) (prepend (empirical w.2.2.1 w.2.2.2)
          (if Safe A st' T H v δ L (t+1) then
            exec A T H R v δ L fuel (t+1) st' (fun i => z i.succ)
          else (none,[])))
       else ((RowSelector.rowPick A B v).map Sum.inl, []))

theorem exec_zero (A : Matrix n) (T H R : ℕ) (v δ : ℝ) (L t : ℕ)
    (st : GroupedPrefix.State n N k) (z : Fin 0 → GroupedPrivateAtom.Seeds) :
    exec A T H R v δ L 0 t st z = (GroupedStageAnswer.pathReply A st.tape st.draws v δ L T, []) := rfl

theorem exec_succ (A : Matrix n) (T H R : ℕ) (v δ : ℝ) (L fuel t : ℕ)
    (st : GroupedPrefix.State n N k) (z : Fin (fuel+1) → GroupedPrivateAtom.Seeds) :
    let w := GroupedPrivateTrial.sample A T H R v δ L t st (z 0)
    let G := GroupedTransition.groupMap A T H v δ L st t
    let B := GroupedTransition.rowsAfter A T H R v δ L st t w.1
    let st' := GroupedTransition.advance A T H R v δ L st t w
    exec A T H R v δ L (fuel+1) t st z =
      prepend (survey G R w.1)
        (if (RestrictedSolve.feasible A B v).Nonempty then
          prepend (cover w.2.1) (prepend (empirical w.2.2.1 w.2.2.2)
            (if Safe A st' T H v δ L (t+1) then
              exec A T H R v δ L fuel (t+1) st' (fun i => z i.succ)
            else (none,[])))
         else ((RowSelector.rowPick A B v).map Sum.inl, [])) := rfl

omit [NeZero n] in
/-- Completing later rounds keeps the known rows and the stopping test at
every already written time, including on paths that have probability zero. -/
theorem past_decision (A : Matrix n) (T H R : ℕ) (v δ : ℝ) (L fuel t j : ℕ)
    (st : GroupedPrefix.State n N k) (w : Fin fuel → GroupedKernel.Outcome n H N k) (hj : j<t) :
    let finished := (GroupedPathQueries.instrument A T H R v δ L fuel t st w).1
    GroupedTrial.rows finished.tape finished.draws T j =
      GroupedTrial.rows st.tape st.draws T j ∧
    (Safe A finished T H v δ L (j+1) ↔ Safe A st T H v δ L (j+1)) := by
  induction fuel generalizing t st with
  | zero => exact ⟨rfl,Iff.rfl⟩
  | succ f ih =>
    let x := (GroupedTransition.sanitize A T H R v δ L st t (w 0).1,(w 0).2)
    let st' := GroupedTransition.advance A T H R v δ L st t (w 0)
    obtain ⟨hr,hs⟩ := ih (t+1) st' (fun i => w i.succ) (by omega)
    exact ⟨hr.trans (GroupedPrefix.rows_before st T t x hj),
      hs.trans (GroupedEarlyExit.past_decision A st T H v δ L t j hj x).2.1⟩

omit [NeZero n] in
/-- The static, truncated full path obeys exactly the operational branching
equation: one batch at an infeasible LP, three through the cutoff test. -/
theorem pathExec_succ (A : Matrix n) (T H R : ℕ) (v δ : ℝ) (L fuel t : ℕ)
    (st : GroupedPrefix.State n N k) (u : Fin (fuel+1) → GroupedKernel.Outcome n H N k)
    (ht : t<T) :
    let w := u 0
    let G := GroupedTransition.groupMap A T H v δ L st t
    let B := GroupedTransition.rowsAfter A T H R v δ L st t w.1
    let st' := GroupedTransition.advance A T H R v δ L st t w
    EarlyPublicRaw.pathExec A T H R v δ L (fuel+1) t st u =
      prepend (survey G R w.1)
        (if (RestrictedSolve.feasible A B v).Nonempty then
          prepend (cover w.2.1) (prepend (empirical w.2.2.1 w.2.2.2)
            (if Safe A st' T H v δ L (t+1) then
              EarlyPublicRaw.pathExec A T H R v δ L fuel (t+1) st' (fun i => u i.succ)
            else (none,[])))
         else ((RowSelector.rowPick A B v).map Sum.inl, [])) := by
  let w := u 0
  let B := GroupedTransition.rowsAfter A T H R v δ L st t w.1
  let st' := GroupedTransition.advance A T H R v δ L st t w
  let G := GroupedTransition.groupMap A T H v δ L st t
  let run := GroupedPathQueries.instrument A T H R v δ L fuel (t+1) st' (fun i => u i.succ)
  have past := past_decision A T H R v δ L fuel (t+1) t st' (fun i => u i.succ) (by omega)
  have held : GroupedTrial.rows run.1.tape run.1.draws T t = B :=
    past.1.trans (GroupedPrefix.rows_now st T t ht
      (GroupedTransition.sanitize A T H R v δ L st t w.1, w.2))
  have safe : Safe A run.1 T H v δ L (t+1) ↔ Safe A st' T H v δ L (t+1) := past.2
  change (loop A run.1 T H v δ L (fuel+1) t,
    (batches G R w ++ run.2).take (issued A run.1 T H v δ L (fuel+1) t)) =
    prepend (survey G R w.1)
      (if (RestrictedSolve.feasible A B v).Nonempty then
        prepend (cover w.2.1) (prepend (empirical w.2.2.1 w.2.2.2)
          (if Safe A st' T H v δ L (t+1) then
            EarlyPublicRaw.pathExec A T H R v δ L fuel (t+1) st' (fun i => u i.succ)
           else (none,[])))
       else ((RowSelector.rowPick A B v).map Sum.inl, []))
  simp only [loop,issued,held,safe]
  by_cases hf : (RestrictedSolve.feasible A B v).Nonempty
  · by_cases hs : Safe A st' T H v δ L (t+1)
    · simp only [if_pos hf,if_pos hs]
      rw [Nat.add_comm 3]
      rfl
    · simp only [if_pos hf,if_neg hs]
      rfl
  · simp only [if_neg hf]
    rfl

/-- Pointwise identity for every seed, including seeds on failing paths. -/
theorem exec_eq (A : Matrix n) (T H R : ℕ) (v δ : ℝ) (L fuel t : ℕ)
    (st : GroupedPrefix.State n N k) (z : Fin fuel → GroupedPrivateAtom.Seeds)
    (bound : t+fuel ≤ T) :
    exec A T H R v δ L fuel t st z = EarlyPublicRaw.raw A T H R v δ L fuel t st z := by
  induction fuel generalizing t st with
  | zero => rfl
  | succ f ih =>
    rw [exec_succ]
    unfold EarlyPublicRaw.raw
    rw [pathExec_succ A T H R v δ L f t st _ (by omega)]
    simp only [UniformTreePath.path,Fin.cons_zero,Fin.cons_succ]
    rw [ih (t+1) _ (fun i => z i.succ) (by omega)]
    rfl

#print axioms exec_eq

end
end Paper01.Upper.EarlyPublicDecision
