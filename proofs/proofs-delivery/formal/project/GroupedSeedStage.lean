import GroupedPrivateMain
import GroupedPathQueries
import GroupedCausality

/-! The concrete addresses and reply of one grouped threshold stage for a
single external private seed. Causality is checked in the order in which the
three sets of lines are revealed; costs and success refer to this same path. -/
namespace Paper01.Upper.GroupedSeedStage
open DenseStage GroupedParameters StageBudget DenseStageCausality
noncomputable section
variable {n : ℕ} [NeZero n]

def exec (A : Matrix n) (a ξ : ℝ) (j : ℕ) (v : ℝ) (u : unitInterval) :
    DensePairCausal.Outcome n :=
  let w := GroupedPrivateMain.stage A a ξ j v u
  (GroupedMain.reply A a ξ j v w,
    GroupedPathQueries.stageTrace A a ξ j v (GroupedMain.base n _ _) w)

theorem answer_eq (A : Matrix n) (a ξ : ℝ) (j : ℕ) (v : ℝ) (u : unitInterval) :
    (exec A a ξ j v u).1 = GroupedMain.reply A a ξ j v (GroupedPrivateMain.stage A a ξ j v u) := rfl

theorem queries_eq (A : Matrix n) (a ξ : ℝ) (j : ℕ) (v : ℝ) (u : unitInterval) :
    (exec A a ξ j v u).2 = GroupedPathQueries.stageTrace A a ξ j v
      (GroupedMain.base n _ _) (GroupedPrivateMain.stage A a ξ j v u) := rfl

theorem slot_count (A : Matrix n) (a ξ : ℝ) (j : ℕ) (v : ℝ) (u : unitInterval) :
    (exec A a ξ j v u).2.length = 3*steps a (tolerance j) :=
  (GroupedPathQueries.instrument_cost A _ _ _ v _ _ _ _ _ (GroupedPrivateMain.stage A a ξ j v u)).1

theorem cost (A : Matrix n) (a ξ : ℝ) (hξ : 0 < ξ) (hξ' : ξ < 1)
    (j : ℕ) (v : ℝ) (u : unitInterval) :
    ((exec A a ξ j v u).2.map Finset.card).sum ≤
      DenseSchedule.queryStage n (H a) a (κ a) ξ j :=
  (GroupedPathQueries.stageCount A a ξ hξ hξ' j v (GroupedMain.base n _ _)
    (GroupedPrivateMain.stage A a ξ j v u)).2

private def raw (A : Matrix n) (a ξ : ℝ) (j : ℕ) (v : ℝ) (u : unitInterval) :=
  let e := tolerance j
  let T := steps a e
  GroupedCausality.exec A T (H a) (survey n a e ξ) v (delta a e) (potentialDepth n)
    T 0 (GroupedMain.base n (columns n a e ξ) (k n a e ξ)) (GroupedPrivateTrial.expand T u)

private theorem exec_eq_raw (A : Matrix n) (a ξ : ℝ) (j : ℕ) (v : ℝ) (u : unitInterval) :
    exec A a ξ j v u = raw A a ξ j v u := by
  apply Prod.ext
  · exact (GroupedCausality.pathExec_answer A _ _ _ v _ _ _ 0 (GroupedMain.base n _ _)
      (GroupedPrivateMain.stage A a ξ j v u)).symm
  · rfl

/-- Observationally identical transcripts determine the returned strategy
and the sequence of all three within-round query batches. -/
theorem same (A A' : Matrix n) (a ξ : ℝ) (j : ℕ) (v : ℝ) (u : unitInterval)
    (obs : ReadAgree A A' (exec A a ξ j v u).2) :
    exec A a ξ j v u = exec A' a ξ j v u := by
  rw [exec_eq_raw] at obs
  rw [exec_eq_raw, exec_eq_raw]
  exact GroupedCausality.stage_same A A' _ _ _ v _ _ (GroupedMain.base n _ _)
    (GroupedPrivateTrial.expand _ u) obs

/-- Before query batch p, the common seed and the answers up through p−1
determine the next batch, even when it is the middle of a grouped round. -/
theorem next (A A' : Matrix n) (a ξ : ℝ) (j : ℕ) (v : ℝ) (u : unitInterval)
    (p : ℕ) (obs : ReadAgree A A' ((exec A a ξ j v u).2.take p)) :
    (exec A a ξ j v u).2.take (p+1) = (exec A' a ξ j v u).2.take (p+1) := by
  rw [exec_eq_raw] at obs
  rw [exec_eq_raw, exec_eq_raw]
  exact GroupedCausality.stage_next A A' _ _ _ v _ _ (GroupedMain.base n _ _)
    (GroupedPrivateTrial.expand _ u) p obs

#print axioms same
#print axioms next
#print axioms cost
end
end Paper01.Upper.GroupedSeedStage
