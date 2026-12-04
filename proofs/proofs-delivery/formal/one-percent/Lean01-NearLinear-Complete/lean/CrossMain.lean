import CrossPlan
import CrossGoodCost
import CrossTrimmedRun
import CrossExplicitCompiler
import CrossCoins
import CrossAsymptotic

/-! End-to-end private-coin solver in paper 01's exact entry-query model.
The unknown table occurs only after the rule and its transcript decoder are
fixed. A single probability event guarantees the value and both strategies. -/
namespace BinaryReduction.CrossMain

open Paper01.Adaptive Paper01.Upper.IntervalSolver
open CrossParameters
noncomputable section

abbrev Cell (n : ℕ) := Fin n × Fin n
abbrev Seed (n : ℕ) (s : ℝ) := CrossCoins.Coins n (m n s)
abbrev Matrix (n : ℕ) := Fin n → Fin n → ℚ

def trace {n : ℕ} {s : ℝ} (ask : Seed n s → Rule (Cell n) ℚ)
    (A : Matrix n) (z : Seed n s) : Transcript (Cell n) ℚ :=
  run (ask z) (fun _ p => A p.1 p.2) (rounds s)

def Good {n : ℕ} [NeZero n] (A : Matrix n) (s : ℝ) (rep : CrossTrimmedRun.Report n) : Prop :=
  let Ar := fun i j => (A i j : ℝ)
  |rep.value - gameValue Ar| ≤ s/2 ∧ fullGap Ar rep.row rep.col ≤ s

def queryRule {n : ℕ} [NeZero n] {s : ℝ} (hs : 0<s) (z : Seed n s) :
    Rule (Cell n) ℚ :=
  CrossExplicitCompiler.rule 0 (CrossPlan.cells (delta_pos hs) z.1 z.2) (Q n s)

def decoder {n : ℕ} [NeZero n] {s : ℝ} (hs : 0<s) (z : Seed n s) :
    Transcript (Cell n) ℚ → CrossTrimmedRun.Report n :=
  CrossExplicitCompiler.read 0 (fun a =>
    CrossTrimmedRun.report (N_pos s) (delta s)
      (CrossPlan.stream (delta_pos hs) z.1 z.2 a (N s)))

/-- One protocol, common to all bounded rational inputs of a given size
and accuracy. The hard entry budget applies to every tape, even on failure,
and is at most n² by definition. Empty batches count towards the horizon. -/
theorem queryRule_correct (n : ℕ) [NeZero n] (s : ℝ) (hs : 0<s) (hs1 : s≤1) :
    ∀ A : Matrix n, (∀ i j, A i j ∈ Set.Icc (0:ℚ) 1) →
      (∀ z : Seed n s, (trace (queryRule hs) A z).length = 2*⌈1/s⌉₊+3 ∧
        queryCount (trace (queryRule hs) A z) ≤ Q n s) ∧
      (2/3:ℝ) ≤ (CrossCoins.law n (m n s)).real
        {z | Good A s (decoder hs z (trace (queryRule hs) A z))} ∧
      (Q n s : ℝ) ≤ 30000*n*Real.log (2*(n:ℝ))^2 / s^5 := by
  classical
  have hn : 0<n := Nat.pos_of_ne_zero (NeZero.ne n)
  let inst : NeZero (m n s) := ⟨(m_pos hn s).ne'⟩
  let hδ := delta_pos hs
  let output := CrossTrimmedRun.report (n:=n) (N_pos s) (delta s)
  let plan (z : Seed n s) := CrossPlan.cells hδ z.1 z.2
  let ans (z : Seed n s) (a : CrossPlan.Oracle n) :=
    output (CrossPlan.stream hδ z.1 z.2 a (N s))
  let ask := @queryRule n _ s hs
  let read := @decoder n _ s hs
  intro A bounds
  let a : CrossPlan.Oracle n := fun p => A p.1 p.2
  have original : CrossPlan.pay a = fun i j => (A i j : ℝ) :=
    CrossPlan.pay_eq a (fun p => bounds p.1 p.2)
  have laws (z : Seed n s) :
      (trace ask A z).length = rounds s ∧ queryCount (trace ask A z) ≤ Q n s ∧
        (((Finset.range (rounds s)).biUnion (plan z a)).card ≤ Q n s →
          read z (trace ask A z) = ans z a) :=
    CrossExplicitCompiler.explicit_run (CrossPlan.causal hδ z.1 z.2 (N s) output)
      0 (Q n s) a
  refine ⟨fun z => ⟨(laws z).1.trans (rounds_eq s), (laws z).2.1⟩, ?_, ?_⟩
  · apply CrossCoins.success_probability
      (CrossRun.rowScore (CrossPlan.pay a) (k:=k n s))
      (CrossRun.colScore (CrossPlan.pay a) (k:=k n s)) (b n s) (m n s) (hit_budget hn s)
    intro r c hr hc
    change Good A s (read (r,c) (trace ask A (r,c)))
    rw [(laws (r,c)).2.2 (CrossGoodCost.good_cost hs r c a hr hc)]
    obtain ⟨hgap, hval⟩ := CrossTrimmedRun.ideal_report_target
      (CrossPlan.pay a) (CrossPlan.pay_range a) hs r c
    change |(ans (r,c) a).value - gameValue (fun i j => (A i j:ℝ))| ≤ s/2 ∧
      fullGap (fun i j => (A i j:ℝ)) (ans (r,c) a).row (ans (r,c) a).col ≤ s
    rw [← original]
    exact ⟨hval,hgap⟩
  · exact query_bound n hn s hs hs1

/-- Existence form with the protocol chosen before the input; useful for
instantiating the separate search and value tasks of section 10. -/
theorem complete (n : ℕ) [NeZero n] (s : ℝ) (hs : 0<s) (hs1 : s≤1) :
    ∃ (ask : Seed n s → Rule (Cell n) ℚ)
      (read : Seed n s → Transcript (Cell n) ℚ → CrossTrimmedRun.Report n),
    ∀ A : Matrix n, (∀ i j, A i j ∈ Set.Icc (0:ℚ) 1) →
      (∀ z : Seed n s, (trace ask A z).length = 2*⌈1/s⌉₊+3 ∧
        queryCount (trace ask A z) ≤ Q n s) ∧
      (2/3:ℝ) ≤ (CrossCoins.law n (m n s)).real
        {z | Good A s (read z (trace ask A z))} ∧
      (Q n s : ℝ) ≤ 30000*n*Real.log (2*(n:ℝ))^2 / s^5 :=
  ⟨queryRule hs, decoder hs, queryRule_correct n s hs hs1⟩

#print axioms queryRule_correct
#print axioms complete
end
end BinaryReduction.CrossMain
