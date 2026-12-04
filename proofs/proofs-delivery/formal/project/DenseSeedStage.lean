import BatchListPlan
import CausalComposition
import DensePrivateCausal
import DenseMainSeed
import DensePathCost

/-! A complete dense stage at a fixed private uniform seed. Actual finite
batches are listed in a canonical order and padded after an early stop.
The returned state is precisely the one used by the probability theorem.
-/
namespace Paper01.Upper.DenseSeedStage
open Finset
noncomputable section

variable {n : ℕ} [NeZero n]
abbrev Board (n : ℕ) := (Fin n × Fin n → ℚ)

def realBoard (A : Board n) : DenseStage.Matrix n :=
  fun i j => (A (i,j) : ℝ)

def actual (ξ : ℝ) (j : ℕ) (x : DenseOuter.State n) (u : unitInterval) (A : Board n) :=
  DensePrivateCausal.stageExec (DenseExplicit.rows n ξ j)
    (DenseExplicit.columns n ξ j) (DenseExplicit.empirical n ξ j) (realBoard A)
    (DenseOuter.mid x) (StageBudget.tolerance j) (1/4) u

private def activePlan (ξ : ℝ) (j : ℕ) (x : DenseOuter.State n) (u : unitInterval) :
    CausalCompiler.Plans (Fin n × Fin n) ℚ :=
  fun A t => BatchListPlan.packet (actual ξ j x u A).2 t

def plan (ξ : ℝ) (j : ℕ) (x : DenseOuter.State n) (u : unitInterval) :
    CausalCompiler.Plans (Fin n × Fin n) ℚ :=
  if x.isSome then activePlan ξ j x u else fun _ _ => []

private theorem spec (ξ : ℝ) (j : ℕ) (x : DenseOuter.State n) (u : unitInterval) (A : Board n) :
    (actual ξ j x u A).1 = DenseTrialPaths.pathReply (realBoard A) (DenseOuter.mid x)
      (StageBudget.tolerance j) (1/4) (DenseMainSeed.sample (realBoard A) ξ j x u) ∧
    (actual ξ j x u A).2.length ≤ 1+3*DenseBasicSchedule.steps j ∧
      DenseBasicTrace.spent (actual ξ j x u A).2 ≤ DenseBasicSchedule.entrySlots n ξ j :=
  DensePathCost.path_spec (realBoard A) j (DenseOuter.mid x) (DenseMainSeed.sample (realBoard A) ξ j x u)

private theorem reads (ξ : ℝ) (j : ℕ) (x : DenseOuter.State n) (u : unitInterval) {A B : Board n}
    {t : ℕ} (h : CausalCompiler.agree (activePlan ξ j x u) A B t) :
    DenseStageCausality.ReadAgree (realBoard A) (realBoard B) ((actual ξ j x u A).2.take t) := by
  have hp := BatchListPlan.covers (fun ij => A ij = B ij) (actual ξ j x u A).2 t h
  intro S hS i k hik
  exact congrArg (fun z : ℚ => (z:ℝ)) (hp S hS (i,k) hik)

/-- The same fixed external seed works on all boards. Neither the next
cell address list nor the returned state uses any unobserved entry. -/
private theorem active_causal (ξ : ℝ) (j : ℕ) (x : DenseOuter.State n) (u : unitInterval) :
    CausalCompiler.Causal (fun _ => True) (activePlan ξ j x u)
      (fun A => DenseOuter.advance (realBoard A) (1/4) (DenseExplicit.rows n ξ)
        (DenseExplicit.columns n ξ) (DenseExplicit.empirical n ξ) j x
        (DenseMainSeed.sample (realBoard A) ξ j x u))
      (1+3*DenseBasicSchedule.steps j) := by
  constructor
  · intro A B _ _ t _ h
    have he : (actual ξ j x u A).2.take (t+1) = (actual ξ j x u B).2.take (t+1) :=
      DensePrivateCausal.stage_next _ _ _ _ _ _ _ _ _ t (reads ξ j x u h)
    exact ((BatchListPlan.packet_take _ t).symm.trans
      (congrArg (fun L => BatchListPlan.packet L t) he)).trans (BatchListPlan.packet_take _ t)
  · intro A B _ _ h
    have hp := reads ξ j x u h
    rw [List.take_of_length_le (spec ξ j x u A).2.1] at hp
    have he : actual ξ j x u A = actual ξ j x u B :=
      DensePrivateCausal.stage_same _ _ _ _ _ _ _ _ _ hp
    have hout := (spec ξ j x u A).1.symm.trans ((congrArg Prod.fst he).trans (spec ξ j x u B).1)
    simp only [DenseOuter.advance, hout]

set_option maxHeartbeats 3000000 in
theorem causal (ξ : ℝ) (j : ℕ) (x : DenseOuter.State n) (u : unitInterval) :
    CausalCompiler.Causal (fun _ => True) (plan ξ j x u)
      (fun A => DenseOuter.advance (realBoard A) (1/4) (DenseExplicit.rows n ξ)
        (DenseExplicit.columns n ξ) (DenseExplicit.empirical n ξ) j x
        (DenseMainSeed.sample (realBoard A) ξ j x u))
      (1+3*DenseBasicSchedule.steps j) := by
  cases x with
  | none =>
    simp only [plan, Option.isSome_none, Bool.false_eq_true, if_false, DenseOuter.advance,
      Option.bind_none]
    exact ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  | some b =>
    simp only [plan, Option.isSome_some, if_true]
    exact active_causal ξ j (some b) u

/-- Sum of actual entry requests over the fixed padded stage remains
bounded by the paper's deterministic sample budget on every input. -/
theorem cost (ξ : ℝ) (j : ℕ) (x : DenseOuter.State n) (u : unitInterval) (A : Board n) :
    ∑ t ∈ range (1+3*DenseBasicSchedule.steps j), (plan ξ j x u A t).length ≤
      DenseBasicSchedule.entrySlots n ξ j := by
  have he (L : List (DenseBasicTrace.Batch n)) : BatchListPlan.total L = DenseBasicTrace.spent L := by
    induction L with
    | nil => rfl
    | cons a L ih => simp only [BatchListPlan.total, DenseBasicTrace.spent, ih]
  cases x with
  | none => simp [plan]
  | some b =>
    exact (BatchListPlan.padding_cost _ _).trans ((he _).le.trans (spec ξ j (some b) u A).2.2)

#print axioms causal
#print axioms cost
end
end Paper01.Upper.DenseSeedStage
