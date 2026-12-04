import EarlyPublicDecision
import GroupedCausality

/-! On a common private seed, agreement on the entries actually read is
enough to determine the same first infeasible restricted problem, the same
empirical tally cutoff, and the same returned certificate at either exit. -/
namespace Paper01.Upper.EarlyPublicCausal
open DenseStage DensePairCausal DenseStageCausality GroupedReadState GroupedTransition
open scoped Classical
noncomputable section
variable {n N k : ℕ} [NeZero n]

omit [NeZero n] in
private theorem prepend_eq {A A' : Matrix n} {b b' : DenseBasicTrace.Batch n}
    {x y : Outcome n} (h : b = b') (tail : Agree A A' b → Coupled A A' x y) :
    Coupled A A' (prepend b x) (prepend b' y) := by
  subst b'
  exact cons_coupled _ _ _ tail

omit [NeZero n] in
private theorem safe_eq {A A' : Matrix n} {st : GroupedPrefix.State n N k}
    {T H L t : ℕ} {v δ : ℝ} (obs : Obs A A' st T v δ L t) :
    GroupedEarlyExit.Safe A st T H v δ L t ↔ GroupedEarlyExit.Safe A' st T H v δ L t := by
  unfold GroupedEarlyExit.Safe
  apply forall_congr'
  intro i
  rw [GroupedPrefix.tally_before _ (GroupedTrial.marks
    (GroupedTrial.data A' st.tape st.draws T v δ L) v δ) t
    (fun u hu => by simp only [GroupedTrial.marks, obs.data u hu]) i]

theorem exec_coupled {A A' : Matrix n} (T H R : ℕ) (v δ : ℝ) (L fuel t : ℕ)
    (st : GroupedPrefix.State n N k) (z : Fin fuel → GroupedPrivateAtom.Seeds)
    (endAt : t + fuel = T) (obs : Obs A A' st T v δ L t) :
    Coupled A A' (EarlyPublicDecision.exec A T H R v δ L fuel t st z)
      (EarlyPublicDecision.exec A' T H R v δ L fuel t st z) := by
  induction fuel generalizing t st with
  | zero =>
    have eqt : t = T := by omega
    subst t
    simp only [EarlyPublicDecision.exec_zero, GroupedReadState.pathReply_eq obs]
    exact coupled_refl _
  | succ f ih =>
    let w := GroupedPrivateTrial.sample A T H R v δ L t st (z 0)
    let w' := GroupedPrivateTrial.sample A' T H R v δ L t st (z 0)
    let B := rowsAfter A T H R v δ L st t w.1
    let B' := rowsAfter A' T H R v δ L st t w'.1
    have tags : w.1 = w'.1 :=
      congrArg (fun gs => GroupedPrivateAtom.survey gs R (z 0).1) (groups_eq (H:=H) obs)
    have rows : B = B' := (rowsAfter_eq (R:=R) obs w.1).trans
      (congrArg (rowsAfter A' T H R v δ L st t) tags)
    obtain ⟨hs,more⟩ := GroupedCoupleStep.parts (H:=H) (R:=R) obs (z 0)
    rw [EarlyPublicDecision.exec_succ, EarlyPublicDecision.exec_succ]
    change Coupled A A' (prepend (GroupedRoundQueries.survey (groupMap A T H v δ L st t) R w.1) _)
      (prepend (GroupedRoundQueries.survey (groupMap A' T H v δ L st t) R w'.1) _)
    apply prepend_eq hs
    intro surveyRead
    have rowData : RowAgree A A' B :=
      fun i hi j => congrFun (rowsAfter_agree obs w.1 surveyRead i hi) j
    have feq : RestrictedSolve.feasible A B v = RestrictedSolve.feasible A' B' v :=
      (known_feasible_eq v rowData).trans (congrArg (fun b => RestrictedSolve.feasible A' b v) rows)
    have req : RowSelector.rowPick A B v = RowSelector.rowPick A' B' v :=
      (RowSelector.rowPick_agrees B v rowData).trans (congrArg (fun b => RowSelector.rowPick A' b v) rows)
    by_cases live : (RestrictedSolve.feasible A B v).Nonempty
    · have live' := feq ▸ live
      rw [if_pos live, if_pos live']
      obtain ⟨coverEq,empEq⟩ := more surveyRead
      change Coupled A A' (prepend (GroupedRoundQueries.cover w.2.1) _)
        (prepend (GroupedRoundQueries.cover w'.2.1) _)
      apply prepend_eq (congrArg GroupedRoundQueries.cover coverEq)
      intro coverRead
      have atomEq : w = w' := empEq coverRead
      change Coupled A A' (prepend (GroupedRoundQueries.empirical w.2.2.1 w.2.2.2) _)
        (prepend (GroupedRoundQueries.empirical w'.2.2.1 w'.2.2.2) _)
      apply prepend_eq (congrArg (fun a : GroupedKernel.Outcome n H N k =>
        GroupedRoundQueries.empirical a.2.2.1 a.2.2.2) atomEq)
      intro empRead
      let nextSt := advance A T H R v δ L st t w
      let nextSt' := advance A' T H R v δ L st t w'
      have stEq : nextSt = nextSt' := (advance_eq (R:=R) obs w).trans
        (congrArg (advance A' T H R v δ L st t) atomEq)
      have upd : Obs A A' nextSt T v δ L (t+1) :=
        extend_obs obs (by omega) w surveyRead coverRead empRead
      change Coupled A A'
        (if GroupedEarlyExit.Safe A nextSt T H v δ L (t+1) then
          EarlyPublicDecision.exec A T H R v δ L f (t+1) nextSt (fun i => z i.succ) else _)
        (if GroupedEarlyExit.Safe A' nextSt' T H v δ L (t+1) then
          EarlyPublicDecision.exec A' T H R v δ L f (t+1) nextSt' (fun i => z i.succ) else _)
      rw [←stEq, (safe_eq upd : GroupedEarlyExit.Safe A nextSt T H v δ L (t+1) ↔ _)]
      split
      · exact ih (t+1) nextSt (fun i => z i.succ) (by omega) upd
      · exact coupled_refl _
    · have dead' : ¬(RestrictedSolve.feasible A' B' v).Nonempty := feq ▸ live
      rw [if_neg live, if_neg dead', req]
      exact coupled_refl _

#print axioms exec_coupled
end
end Paper01.Upper.EarlyPublicCausal
