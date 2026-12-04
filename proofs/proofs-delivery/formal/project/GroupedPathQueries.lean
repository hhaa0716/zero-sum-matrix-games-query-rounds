import GroupedRoundQueries
import GroupedTransition
import GroupedParameters
import TrialPaths

/-! The grouped threshold trial of §5 records addresses on exactly the
prefix state used by the path probability and by the strategy selector.
Each group survey contributes one batch across all groups. -/
namespace Paper01.Upper.GroupedPathQueries
open Finset DenseStage
open scoped Classical
noncomputable section
variable {n N k : ℕ} [NeZero n]

abbrev Batch (n : ℕ) := Finset (Fin n × Fin n)

/-- Run from the supplied prefix and return both the final state and the
actual groups of cells read, in time order. The number of remaining rounds
may be shorter than the full trial horizon T. -/
def instrument (A : Matrix n) (T H R : ℕ) (v δ : ℝ) (L : ℕ) :
    (f : ℕ) → ℕ → GroupedPrefix.State n N k →
      (Fin f → GroupedKernel.Outcome n H N k) →
        GroupedPrefix.State n N k × List (Batch n)
  | 0, _, st, _ => (st, [])
  | f+1, t, st, w =>
    let g := GroupedTransition.groupMap A T H v δ L st t
    let next := GroupedTransition.advance A T H R v δ L st t (w 0)
    let tail := instrument A T H R v δ L f (t+1) next (fun i => w i.succ)
    (tail.1, GroupedRoundQueries.batches g R (w 0) ++ tail.2)

omit [NeZero n] in
theorem instrument_leaf (A : Matrix n) (T H R : ℕ) (v δ : ℝ) (L f t : ℕ)
    (st : GroupedPrefix.State n N k) (w : Fin f → GroupedKernel.Outcome n H N k) :
    (instrument A T H R v δ L f t st w).1 =
      TrialPaths.leaf (fun u s => GroupedTransition.advance A T H R v δ L s u) t st w := by
  induction f generalizing t st with
  | zero => rfl
  | succ f ih =>
    exact ih (t+1) (GroupedTransition.advance A T H R v δ L st t (w 0)) (fun i => w i.succ)

omit [NeZero n] in
/-- This bound holds for every branch, including branches having zero
probability under the actual grouped sampler. -/
theorem instrument_cost (A : Matrix n) (T H R : ℕ) (v δ : ℝ) (L f t : ℕ)
    (st : GroupedPrefix.State n N k) (w : Fin f → GroupedKernel.Outcome n H N k) :
    let tr := (instrument A T H R v δ L f t st w).2
    tr.length = 3*f ∧ (tr.map card).sum ≤ f*(n*(H*R+N+2*(k+1))) := by
  induction f generalizing t st with
  | zero => simp [instrument]
  | succ f ih =>
    let g := GroupedTransition.groupMap A T H v δ L st t
    let next := GroupedTransition.advance A T H R v δ L st t (w 0)
    obtain ⟨hlen,hcost⟩ := ih (t+1) next (fun i => w i.succ)
    simp only [instrument, List.length_append, List.map_append, List.sum_append]
    constructor
    · rw [GroupedRoundQueries.batch_count,hlen]
      omega
    · calc
        _ ≤ n*(H*R+N+2*(k+1)) + f*(n*(H*R+N+2*(k+1))) :=
          Nat.add_le_add (GroupedRoundQueries.query_count g R (w 0)) hcost
        _ = _ := by ring

abbrev StageState (n : ℕ) (a ξ : ℝ) (j : ℕ) :=
  GroupedPrefix.State n (GroupedParameters.columns n a (StageBudget.tolerance j) ξ)
    (GroupedParameters.k n a (StageBudget.tolerance j) ξ)

abbrev StageChoices (n : ℕ) (a ξ : ℝ) (j : ℕ) :=
  Fin (GroupedParameters.steps a (StageBudget.tolerance j)) →
    GroupedKernel.Outcome n (GroupedParameters.H a)
      (GroupedParameters.columns n a (StageBudget.tolerance j) ξ)
      (GroupedParameters.k n a (StageBudget.tolerance j) ξ)

def stageTrace (A : Matrix n) (a ξ : ℝ) (j : ℕ) (v : ℝ) (base : StageState n a ξ j)
    (w : StageChoices n a ξ j) : List (Batch n) :=
  let e := StageBudget.tolerance j
  let T := GroupedParameters.steps a e
  (instrument A T (GroupedParameters.H a) (GroupedParameters.survey n a e ξ) v
    (GroupedParameters.delta a e) (potentialDepth n) T 0 base w).2

/-- Stage-level budget for the actual δ, survey quota, cover quota,
empirical sample count and number of rounds. -/
theorem stageCount (A : Matrix n) (a ξ : ℝ) (hξ : 0 < ξ) (hξ1 : ξ < 1) (j : ℕ) (v : ℝ)
    (base : StageState n a ξ j) (w : StageChoices n a ξ j) :
    let tr := stageTrace A a ξ j v base w
    tr.length = 3*GroupedParameters.steps a (StageBudget.tolerance j) ∧
      (tr.map card).sum ≤ DenseSchedule.queryStage n (GroupedParameters.H a) a (GroupedParameters.κ a) ξ j := by
  let e := StageBudget.tolerance j
  let T := GroupedParameters.steps a e
  let H := GroupedParameters.H a
  let R := GroupedParameters.survey n a e ξ
  have h := instrument_cost A T H R v (GroupedParameters.delta a e) (potentialDepth n) T 0 base w
  refine ⟨h.1, h.2.trans_eq ?_⟩
  rw [← GroupedParameters.stage_entries (n := n) a ξ hξ hξ1 j]
  dsimp only [T,H,R,e]
  ring

#print axioms instrument_leaf
#print axioms stageCount
end
end Paper01.Upper.GroupedPathQueries
