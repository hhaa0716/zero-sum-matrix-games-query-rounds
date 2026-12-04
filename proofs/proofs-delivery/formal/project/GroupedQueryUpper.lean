import GroupedStageCompiler
import CachedRandomizedCompiler
import GroupedSingleton
import SeededStages
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-! The arbitrary fixed-exponent dense algorithm in the original entry
query interface, including positive dimension one. A single probability
space, rule, and transcript decoder are fixed before choosing the board. -/
namespace Paper01.Upper.GroupedQueryUpper
open Finset MeasureTheory Paper01.Adaptive CausalCompiler StageBudget GroupedParameters
open scoped Classical
noncomputable section

abbrev Seeds (s : ℝ) (hs : 0 < s) := Fin (stages s hs) → unitInterval
def coinLaw (s : ℝ) (hs : 0 < s) : Measure (Seeds s hs) :=
  Measure.pi (fun _ : Fin (stages s hs) => (volume : Measure unitInterval))

instance (s : ℝ) (hs : 0 < s) : IsProbabilityMeasure (coinLaw s hs) := by
  unfold coinLaw
  infer_instance

abbrev MatrixBoard (n : ℕ) := Board (Fin n × Fin n) ℚ
def realBoard {n : ℕ} (A : MatrixBoard n) (i j : Fin n) : ℝ := A (i,j)
def correct {n : ℕ} [NeZero n] (A : MatrixBoard n) (s : ℝ) (b : DenseOuter.State n) :=
  ¬DenseOuter.unsuccessful (realBoard A) s b

def length (n : ℕ) (a s : ℝ) (hs : 0<s) : ℕ :=
  if n=1 then 1 else ∑ j ∈ range (stages s hs), 3*steps a (tolerance j)

def budget (n : ℕ) (a s : ℝ) (hs : 0<s) : ℕ :=
  if n=1 then 1 else ∑ j ∈ range (stages s hs),
    DenseSchedule.queryStage n (H a) a (κ a) (allowance a s) j

private def start (n : ℕ) [NeZero n] : DenseOuter.State n :=
  some (IntervalSolver.initial (GroupedMain.initial n) (GroupedMain.initial n))

private def plan {n : ℕ} [NeZero n] (a s : ℝ) (hs : 0 < s) (w : Seeds s hs) :
    CausalCompiler.Plans (Fin n × Fin n) ℚ :=
  let ξ := allowance a s
  SeededStages.plan (GroupedStageCompiler.plan a ξ) (fun j => 3*steps a (tolerance j))
    (GroupedStageCompiler.draw a ξ) (GroupedStageCompiler.advance a ξ) (stages s hs) 0 (start n) w

private theorem plan_causal {n : ℕ} [NeZero n] (hn : 1<n) (a s : ℝ) (hs : 0<s)
    (w : Seeds s hs) : Causal (fun _ => True) (plan (n:=n) a s hs w)
      (fun A => GroupedPrivateMain.outcome (realBoard A) a s hs w) (length n a s hs) := by
  let ξ := allowance a s
  have h := SeededStages.causal (fun _ => True) (GroupedStageCompiler.plan (n:=n) a ξ)
    (fun j => 3*steps a (tolerance j)) (GroupedStageCompiler.draw a ξ)
    (GroupedStageCompiler.advance a ξ) (GroupedStageCompiler.causal a ξ)
    (stages s hs) 0 (start n) w
  have heq : (fun A : MatrixBoard n => VaryingSeed.run (GroupedStageCompiler.draw a ξ A)
      (GroupedStageCompiler.advance a ξ A) (stages s hs) 0 (start n) w) =
      (fun A => GroupedPrivateMain.outcome (realBoard A) a s hs w) := by rfl
  rw [heq] at h
  simpa only [SeededStages.span_eq, zero_add, length, if_neg (by omega : n≠1), plan, ξ] using h

private theorem plan_cost {n : ℕ} [NeZero n] (hn : 1<n) (a s : ℝ) (hs : 0<s) (hs1 : s<1)
    (w : Seeds s hs) (A : MatrixBoard n) :
    ∑ t ∈ range (length n a s hs), (plan a s hs w A t).length ≤ budget n a s hs := by
  let ξ := allowance a s
  obtain ⟨hξ,hξ1⟩ := allowance_range a hs hs1
  have h := SeededStages.raw_bound (fun _ => True) (GroupedStageCompiler.plan a ξ)
    (fun j => 3*steps a (tolerance j)) (DenseSchedule.queryStage n (H a) a (κ a) ξ)
    (GroupedStageCompiler.draw a ξ) (GroupedStageCompiler.advance a ξ)
    (fun j x z D _ => GroupedStageCompiler.cost a ξ hξ hξ1 j x z D)
    (stages s hs) 0 (start n) w A trivial
  simpa only [length, budget, if_neg (by omega : n≠1), SeededStages.span_eq, zero_add,
    plan, ξ] using h

private def oneAsk : Rule (Fin 1 × Fin 1) ℚ := fun t _ => if t=0 then [(0,0)] else []
private def oneOut (h : Transcript (Fin 1 × Fin 1) ℚ) : DenseOuter.State 1 :=
  match h with
  | [[(_,v)]] => some ⟨(v:ℝ),(v:ℝ),GroupedSingleton.strategy,GroupedSingleton.strategy⟩
  | _ => none

private theorem singleton_ok (A : MatrixBoard 1) (s : ℝ) (hs : 0<s) :
    let h := run oneAsk (fun _ => A) 1
    queryCount h = 1 ∧ correct A s (oneOut h) := by
  dsimp only
  refine ⟨rfl, ?_⟩
  obtain ⟨gap,val⟩ := GroupedSingleton.exact_output (realBoard A)
  change ¬¬ (IntervalSolver.fullGap (realBoard A) _ _ ≤ s ∧
    |((A (0,0):ℝ)+A (0,0))/2 - IntervalSolver.gameValue (realBoard A)| ≤ s/2)
  apply not_not.mpr
  refine ⟨gap.le.trans hs.le,?_⟩
  rw [← val]
  change |((A (0,0):ℝ)+A (0,0))/2-A (0,0)| ≤ s/2
  rw [show ((A (0,0):ℝ)+A (0,0))/2-A (0,0)=0 by ring, abs_zero]
  positivity

/-- The two error tests share an output and an event; the deterministic cap
holds even on failure tapes. All original matrix entries are rational. -/
theorem public_solver {n : ℕ} [NeZero n] (a s : ℝ) (ha : 0<a) (hs : 0<s) (hs1 : s<1) :
    ∃ (ask : Seeds s hs → Rule (Fin n × Fin n) ℚ)
      (out : Seeds s hs → Transcript (Fin n × Fin n) ℚ → DenseOuter.State n),
      ∀ A : MatrixBoard n, (∀ i j, realBoard A i j ∈ Set.Icc (0:ℝ) 1) →
        let tr := fun w => run (ask w) (fun _ => A) (length n a s hs)
        (∀ w, queryCount (tr w) ≤ min (n^2) (budget n a s hs)) ∧
        MeasurableSet {w | correct A s (out w (tr w))} ∧
        5/6 ≤ (coinLaw s hs).real {w | correct A s (out w (tr w))} := by
  by_cases single : n=1
  · subst n
    refine ⟨fun _ => oneAsk, fun _ => oneOut, ?_⟩
    intro A _ tr
    have win (w : Seeds s hs) : correct A s (oneOut (tr w)) := by
      exact (singleton_ok A s hs).2
    have all : {w : Seeds s hs | correct A s (oneOut (tr w))} = Set.univ := Set.eq_univ_of_forall win
    refine ⟨fun w => ?_, by rw [all]; exact MeasurableSet.univ, ?_⟩
    · simp [tr, length, budget, oneAsk, run, queryCount]
    · rw [all, probReal_univ]
      norm_num
  · have hn : 1<n := by have h := NeZero.pos n; omega
    let ok := fun A : MatrixBoard n => ∀ i j, realBoard A i j ∈ Set.Icc (0:ℝ) 1
    let P := fun w : Seeds s hs => plan (n:=n) a s hs w
    let final := fun (w : Seeds s hs) (A : MatrixBoard n) => GroupedPrivateMain.outcome (realBoard A) a s hs w
    have causal (w : Seeds s hs) : Causal ok (P w) (final w) (length n a s hs) := by
      have h := plan_causal hn a s hs w
      exact ⟨fun A B _ _ => h.next A B trivial trivial, fun A B _ _ => h.final A B trivial trivial⟩
    obtain ⟨ask,out,h⟩ := CachedRandomizedCompiler.compile (coinLaw s hs) ok P final (length n a s hs)
      (none : DenseOuter.State n) (fun A z => correct A s z) (5/6) (budget n a s hs) causal
      (fun A _ w => plan_cost hn a s hs hs1 w A)
      (fun A hA => GroupedPrivateMain.success_probability hn (realBoard A) hA a s ha hs hs1)
    refine ⟨ask, out, fun A hA => ?_⟩
    simpa only [Fintype.card_prod, Fintype.card_fin, ← sq] using (h A hA).2

#print axioms public_solver
end
end Paper01.Upper.GroupedQueryUpper
