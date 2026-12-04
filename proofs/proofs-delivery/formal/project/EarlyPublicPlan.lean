import EarlyPublicRun
import BatchListPlan
import CausalComposition

/-! A fixed board and stage seed determine the original stopped trial.
Time slots after an early exit request no entries. Its stage addresses have
measurable fibers, as needed when integrating the actual query count. -/
namespace Paper01.Upper.EarlyPublicStage
open Finset DenseStage GroupedParameters StageBudget
open scoped Classical
noncomputable section
variable {n : ℕ} [NeZero n]

abbrev Board (n : ℕ) := Fin n × Fin n → ℚ
def realBoard (A : Board n) : Matrix n := fun i j => (A (i,j) : ℝ)

def draw (a ξ : ℝ) (A : Board n) (j : ℕ) (x : DenseOuter.State n) (u : unitInterval) :=
  GroupedPrivateMain.stage (realBoard A) a ξ j (DenseOuter.mid x) u

def advance (a ξ : ℝ) (A : Board n) := GroupedOuter.step (EarlyPublicProbability.reply (realBoard A) a ξ)

def actual (a ξ : ℝ) (j : ℕ) (x : DenseOuter.State n) (u : unitInterval) (A : Board n) :=
  EarlyPublicRun.exec (realBoard A) a ξ j (DenseOuter.mid x) u

def activePlan (a ξ : ℝ) (j : ℕ) (x : DenseOuter.State n) (u : unitInterval) :
    CausalCompiler.Plans (Fin n × Fin n) ℚ :=
  fun A t => BatchListPlan.packet (actual a ξ j x u A).2 t

def plan (a ξ : ℝ) (j : ℕ) (x : DenseOuter.State n) (u : unitInterval) :
    CausalCompiler.Plans (Fin n × Fin n) ℚ :=
  if x.isSome then activePlan a ξ j x u else fun _ _ => []

theorem cost (a ξ : ℝ) (hξ : 0 < ξ) (hξ1 : ξ < 1) (j : ℕ)
    (x : DenseOuter.State n) (u : unitInterval) (A : Board n) :
    ∑ t ∈ range (3*steps a (tolerance j)), (plan a ξ j x u A t).length ≤
      DenseSchedule.queryStage n (H a) a (κ a) ξ j := by
  have total (bs : List (Finset (Fin n × Fin n))) : BatchListPlan.total bs = (bs.map card).sum := by
    induction bs with
    | nil => rfl
    | cons b bs ih => simp only [BatchListPlan.total, List.map_cons, List.sum_cons, ih]
  cases x with
  | none => simp [plan]
  | some b =>
    exact (BatchListPlan.padding_cost _ _).trans ((total _).le.trans
      (EarlyPublicRun.cost (realBoard A) a ξ hξ hξ1 j (DenseOuter.mid (some b)) u))

theorem stage_plan_measurable (a ξ : ℝ) (j : ℕ) (x : DenseOuter.State n) (A : Board n)
    (t : ℕ) (P : List (Fin n × Fin n) → Prop) : MeasurableSet {u : unitInterval | P (plan a ξ j x u A t)} := by
  cases x with
  | none =>
    by_cases h : P []
    · simp [plan,h]
    · simp [plan,h]
  | some b =>
    let v := DenseOuter.mid (some b)
    let sample := GroupedPrivateMain.stage (realBoard A) a ξ j v
    let keep (w : GroupedMain.Choices n a ξ j) :=
      P (BatchListPlan.packet (EarlyPublicRun.trace (realBoard A) a ξ j v w) t)
    change MeasurableSet {u : unitInterval | keep (sample u)}
    have ev : {u : unitInterval | keep (sample u)} =
        ⋃ w : {w // keep w}, {u | sample u = w.val} := by
      ext u
      simp only [Set.mem_ofPred_eq,Set.mem_iUnion]
      constructor
      · intro h
        exact ⟨⟨sample u,h⟩,rfl⟩
      · rintro ⟨w, hw⟩
        exact hw.symm ▸ w.property
    rw [ev]
    exact MeasurableSet.iUnion fun w => (GroupedPrivateMain.stage_atom (realBoard A) a ξ j v w.val).1

#print axioms stage_plan_measurable
#print axioms cost
end
end Paper01.Upper.EarlyPublicStage
