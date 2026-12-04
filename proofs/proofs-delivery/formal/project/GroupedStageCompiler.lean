import GroupedSeedStage
import BatchListPlan
import CausalComposition

/-! Compile one §5 threshold trial, with its fixed private uniform seed,
into an adaptive entry-query rule on rational boards. -/
namespace Paper01.Upper.GroupedStageCompiler
open Finset DenseStage GroupedParameters StageBudget
noncomputable section
variable {n : ℕ} [NeZero n]
abbrev Board (n : ℕ) := Fin n × Fin n → ℚ

def realBoard (A : Board n) : Matrix n := fun i j => (A (i,j) : ℝ)

def draw (a ξ : ℝ) (A : Board n) (j : ℕ) (x : DenseOuter.State n) (u : unitInterval) :=
  GroupedPrivateMain.stage (realBoard A) a ξ j (DenseOuter.mid x) u

def advance (a ξ : ℝ) (A : Board n) :=
  GroupedOuter.step (GroupedMain.reply (realBoard A) a ξ)

def actual (a ξ : ℝ) (j : ℕ) (x : DenseOuter.State n) (u : unitInterval) (A : Board n) :=
  GroupedSeedStage.exec (realBoard A) a ξ j (DenseOuter.mid x) u

private def activePlan (a ξ : ℝ) (j : ℕ) (x : DenseOuter.State n) (u : unitInterval) :
    CausalCompiler.Plans (Fin n × Fin n) ℚ :=
  fun A t => BatchListPlan.packet (actual a ξ j x u A).2 t

def plan (a ξ : ℝ) (j : ℕ) (x : DenseOuter.State n) (u : unitInterval) :
    CausalCompiler.Plans (Fin n × Fin n) ℚ :=
  if x.isSome then activePlan a ξ j x u else fun _ _ => []

private theorem readAgree (a ξ : ℝ) (j : ℕ) (x : DenseOuter.State n) (u : unitInterval)
    {A B : Board n} {t : ℕ} (h : CausalCompiler.agree (activePlan a ξ j x u) A B t) :
    DenseStageCausality.ReadAgree (realBoard A) (realBoard B) ((actual a ξ j x u A).2.take t) := by
  have hall := BatchListPlan.covers (fun c => A c = B c) (actual a ξ j x u A).2 t h
  intro S hS i k hik
  exact congrArg (fun z : ℚ => (z:ℝ)) (hall S hS (i,k) hik)

private theorem active_causal (a ξ : ℝ) (j : ℕ) (x : DenseOuter.State n) (u : unitInterval) :
    CausalCompiler.Causal (fun _ => True) (activePlan a ξ j x u)
      (fun A => advance a ξ A j x (draw a ξ A j x u)) (3*steps a (tolerance j)) := by
  constructor
  · intro A B _ _ t _ h
    have he : (actual a ξ j x u A).2.take (t+1) = (actual a ξ j x u B).2.take (t+1) :=
      GroupedSeedStage.next (realBoard A) (realBoard B) a ξ j (DenseOuter.mid x) u t
        (readAgree a ξ j x u h)
    exact ((BatchListPlan.packet_take _ t).symm.trans
      (congrArg (fun L => BatchListPlan.packet L t) he)).trans (BatchListPlan.packet_take _ t)
  · intro A B _ _ h
    have hp := readAgree a ξ j x u h
    have hl : (actual a ξ j x u A).2.length = 3*steps a (tolerance j) := GroupedSeedStage.slot_count ..
    rw [List.take_of_length_le hl.le] at hp
    have he : actual a ξ j x u A = actual a ξ j x u B :=
      GroupedSeedStage.same (realBoard A) (realBoard B) a ξ j (DenseOuter.mid x) u hp
    have replies := congrArg Prod.fst he
    change GroupedMain.reply (realBoard A) a ξ j (DenseOuter.mid x) (draw a ξ A j x u) =
      GroupedMain.reply (realBoard B) a ξ j (DenseOuter.mid x) (draw a ξ B j x u) at replies
    simp only [advance, GroupedOuter.step, replies]

theorem causal (a ξ : ℝ) (j : ℕ) (x : DenseOuter.State n) (u : unitInterval) :
    CausalCompiler.Causal (fun _ => True) (plan a ξ j x u)
      (fun A => advance a ξ A j x (draw a ξ A j x u)) (3*steps a (tolerance j)) := by
  cases x with
  | none =>
    constructor
    · intro A B _ _ t _ _
      simp [plan]
    · intro A B _ _ _
      simp [advance, GroupedOuter.step]
  | some b => exact active_causal a ξ j (some b) u

theorem cost (a ξ : ℝ) (hξ : 0 < ξ) (hξ1 : ξ < 1) (j : ℕ)
    (x : DenseOuter.State n) (u : unitInterval) (A : Board n) :
    ∑ t ∈ range (3*steps a (tolerance j)), (plan a ξ j x u A t).length ≤
      DenseSchedule.queryStage n (H a) a (κ a) ξ j := by
  have total (bs : List (Finset (Fin n × Fin n))) :
      BatchListPlan.total bs = (bs.map card).sum := by
    induction bs with
    | nil => rfl
    | cons b bs ih => simp only [BatchListPlan.total, List.map_cons, List.sum_cons, ih]
  cases x with
  | none => simp [plan]
  | some b =>
    exact (BatchListPlan.padding_cost _ _).trans ((total _).le.trans
      (GroupedSeedStage.cost (realBoard A) a ξ hξ hξ1 j (DenseOuter.mid (some b)) u))

/-- The output of the §8 history-only query rule equals the next state used
by the grouped solver's probability theorem, for this same seed and board. -/
theorem compiled_stage (a ξ : ℝ) (j : ℕ) (x : DenseOuter.State n) (u : unitInterval)
    (A : Board n) :
    let P := plan a ξ j x u
    let T := 3*steps a (tolerance j)
    CausalCompiler.readOutput none (fun _ => True) P
      (fun B => advance a ξ B j x (draw a ξ B j x u)) T
      (Paper01.Adaptive.run (CausalCompiler.queryRule (fun _ => True) P) (fun _ => A) T) =
    advance a ξ A j x (draw a ξ A j x u) :=
  CausalCompiler.compiled_output (causal a ξ j x u) A trivial none

#print axioms causal
#print axioms cost
#print axioms compiled_stage
end
end Paper01.Upper.GroupedStageCompiler
