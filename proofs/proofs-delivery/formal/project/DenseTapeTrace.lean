import DenseMainSeed
import VaryingReplay

/-! The addresses charged to a *single private tape* have the same
success/failure output as the law used by the dense upper bound. The
instrumentation stops issuing requests after an absorbing failure. -/
namespace Paper01.Upper.DenseTapeTrace

open DenseMainSeed DenseStage StageBudget DenseExplicit VaryingReplay
open DenseBasicSchedule Finset
noncomputable section

variable {n : ℕ} [NeZero n]

def seedAt {s : ℝ} {hs : 0 < s} (u : Seeds s hs) (j : ℕ) : unitInterval :=
  if h : j < stages s hs then u ⟨j,h⟩ else 0

def state (A : Matrix n) (s : ℝ) (hs : 0 < s) (u : Seeds s hs) (j : ℕ) : DenseOuter.State n :=
  let ξ := allowance s hs
  replayState (sample A ξ) (DenseOuter.advance A (1/4) (rows n ξ) (columns n ξ) (empirical n ξ))
    (seedAt u) (some (IntervalSolver.initial (DenseMain.initial n) (DenseMain.initial n))) j

def path (A : Matrix n) (s : ℝ) (hs : 0 < s) (u : Seeds s hs) (j : ℕ) :
    DensePathCost.StagePath n (allowance s hs) j :=
  sample A _ j (state A s hs u j) (seedAt u j)

/-- States, responses, and actual matrix address lists for each stage. -/
def stageReport (A : Matrix n) (s : ℝ) (hs : 0 < s) (u : Seeds s hs) (j : ℕ) :
    DenseOuter.State n × List (DenseBasicTrace.Batch n) :=
  match state A s hs u j with
  | none => (none, [])
  | some b =>
    let r := DensePathCost.execPath A j (IntervalSolver.midpoint b) (path A s hs u j)
    (DenseOuter.update b r.1, r.2)

/-- The response delivered by these precise addresses feeds the next
state of the same fixed-seed execution. -/
theorem report_next (A : Matrix n) (s : ℝ) (hs : 0 < s) (u : Seeds s hs) (j : ℕ) :
    (stageReport A s hs u j).1 = state A s hs u (j+1) := by
  change _ = DenseOuter.advance A (1/4) _ _ _ j (state A s hs u j) (path A s hs u j)
  cases hh : state A s hs u j with
  | none => simp [stageReport, hh, DenseOuter.advance]
  | some b =>
    simp only [stageReport, hh, DenseOuter.advance, Option.bind_some, DenseOuter.mid]
    rw [(DensePathCost.path_spec A j (IntervalSolver.midpoint b) (path A s hs u j)).1]

/-- Completion of this instrumented history is the private-tape output
used in the probability theorem, for every tape including failures. -/
theorem outcome_eq_terminal (A : Matrix n) (s : ℝ) (hs : 0 < s) (u : Seeds s hs) :
    outcome A s hs u = state A s hs u (stages s hs) := by
  let ξ := allowance s hs
  have h := split_replay (sample A ξ)
    (DenseOuter.advance A (1/4) (rows n ξ) (columns n ξ) (empirical n ξ))
    (seedAt u) (some (IntervalSolver.initial (DenseMain.initial n) (DenseMain.initial n)))
    (stages s hs) 0
  have hfun : (fun j : Fin (stages s hs) => seedAt u (0+j.val)) = u := by
    funext j
    simp [seedAt, j.isLt]
  rw [hfun] at h
  simp only [Nat.zero_add, replayState] at h
  exact h

theorem cost_one_tape (A : Matrix n) (s : ℝ) (hs : 0 < s) (u : Seeds s hs) :
    (∑ j ∈ range (stages s hs), DenseBasicTrace.spent (stageReport A s hs u j).2) ≤
      queries s hs n (allowance s hs) ∧
    (∑ j ∈ range (stages s hs), (stageReport A s hs u j).2.length) ≤ batches s hs := by
  have each (j : ℕ) :
      DenseBasicTrace.spent (stageReport A s hs u j).2 ≤ entrySlots n (allowance s hs) j ∧
      (stageReport A s hs u j).2.length ≤ 1+3*steps j := by
    cases h : state A s hs u j with
    | none => simp [stageReport, h, DenseBasicTrace.spent]
    | some b =>
      have spec := DensePathCost.path_spec A j (IntervalSolver.midpoint b) (path A s hs u j)
      simpa only [stageReport, h] using And.intro spec.2.2 spec.2.1
  exact ⟨sum_le_sum (fun j _ => (each j).1), sum_le_sum (fun j _ => (each j).2)⟩

#print axioms report_next
#print axioms outcome_eq_terminal
#print axioms cost_one_tape
end
end Paper01.Upper.DenseTapeTrace
