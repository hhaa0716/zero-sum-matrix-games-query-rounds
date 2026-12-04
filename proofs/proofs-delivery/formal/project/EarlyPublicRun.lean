import EarlyPublicRaw
import EarlyPublicProbability

/-! Instantiation of the stopped finite paths and their costs at the
actual threshold-stage parameters. The answer and its billed cells are
functions of one sampled path. -/
namespace Paper01.Upper.EarlyPublicRun
open DenseStage GroupedParameters StageBudget
noncomputable section
variable {n : ℕ} [NeZero n]

def trace (A : Matrix n) (a ξ : ℝ) (j : ℕ) (v : ℝ) (w : GroupedMain.Choices n a ξ j) :=
  let e := tolerance j
  GroupedEarlyExit.pathTrace A (steps a e) (H a) (survey n a e ξ) v (delta a e)
    (potentialDepth n) (GroupedMain.base n _ _) w

def exec (A : Matrix n) (a ξ : ℝ) (j : ℕ) (v : ℝ) (u : unitInterval) : DensePairCausal.Outcome n :=
  let w := GroupedPrivateMain.stage A a ξ j v u
  (EarlyPublicProbability.reply A a ξ j v w, trace A a ξ j v w)

theorem exec_eq_raw (A : Matrix n) (a ξ : ℝ) (j : ℕ) (v : ℝ) (u : unitInterval) :
    let e := tolerance j
    let T := steps a e
    exec A a ξ j v u =
      EarlyPublicRaw.raw A T (H a) (survey n a e ξ) v (delta a e) (potentialDepth n)
        T 0 (GroupedMain.base n (columns n a e ξ) (k n a e ξ)) (GroupedPrivateTrial.expand T u) := by
  apply Prod.ext
  · exact (EarlyPublicRaw.path_answer A _ _ _ v _ _ _ 0 (GroupedMain.base n _ _)
      (GroupedPrivateMain.stage A a ξ j v u)).symm
  · rfl

theorem slot_bound (A : Matrix n) (a ξ : ℝ) (j : ℕ) (v : ℝ) (u : unitInterval) :
    (exec A a ξ j v u).2.length ≤ 3*steps a (tolerance j) :=
  (GroupedEarlyExit.pathTrace_cost A _ _ _ v _ _ (GroupedMain.base n _ _)
    (GroupedPrivateMain.stage A a ξ j v u)).1

theorem cost (A : Matrix n) (a ξ : ℝ) (hξ : 0 < ξ) (hξ1 : ξ < 1) (j : ℕ)
    (v : ℝ) (u : unitInterval) :
    ((exec A a ξ j v u).2.map Finset.card).sum ≤ DenseSchedule.queryStage n (H a) a (κ a) ξ j := by
  have h := (GroupedEarlyExit.pathTrace_cost A (steps a (tolerance j)) (H a)
    (survey n a (tolerance j) ξ) v (delta a (tolerance j)) (potentialDepth n) (GroupedMain.base n _ _)
    (GroupedPrivateMain.stage A a ξ j v u)).2
  apply h.trans_eq
  rw [← GroupedParameters.stage_entries (n:=n) a ξ hξ hξ1 j]
  ring

#print axioms exec_eq_raw
#print axioms cost
end
end Paper01.Upper.EarlyPublicRun
