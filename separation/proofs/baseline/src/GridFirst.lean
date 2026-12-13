import WindowUpper
import DecisionAudit

namespace Unified
open Paper01 Paper01.Adaptive Paper01.Upper.CausalCompiler Paper01.Upper.CachedCompiler
open Paper01.FirstReadNormalForm BinaryReduction
noncomputable section

theorem addr_rounds {C E : Type} [DecidableEq C] (plan : Plan C E)
    (A : Board C E) (t : ℕ) :
    addresses (rounds plan A t) = seen plan A t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [rounds,seen,addresses,ih,Function.comp_def]

theorem distinct {C E S : Type} [DecidableEq C] {plan : Plan C E}
    {ok : Board C E → Prop} {answer : Board C E → S} {T : ℕ}
    (h : Causal ok plan answer T) (A : Board C E) (ha : ok A) :
    let tr := run (queryRule ok (cached plan)) (fun _ => A) T
    (addresses tr).card = queryCount tr := by
  dsimp only
  have c := cached_causal h
  rw [compiled_cost c A ha, compiled_rounds c A ha (le_refl T), addr_rounds,
    cached_seen, cached_count]

open MeasureTheory ValueQueryModel WholeWindow FrontUpperSetup FrontUpperParameters FrontUpperBridge
set_option maxHeartbeats 1200000 in
theorem grid (D : InputClass) (t : WholeWindow.Task) {a s : ℝ}
    (ha : 0<a) (ha2 : a≤1/2) (hs : 0<s) :
    PathFeasible D t a s (FrontGridRate.rounds a s) := by
  refine ⟨fun n => (paid n a s:ℝ),paid_rate ha.le (by linarith) hs,?_⟩
  intro n hn
  let P := params n a s ha hs
  let M := FrontGridRate.intervals s
  let T := steps a s
  let ask := FrontGridExecution.rule (n:=n) P (l n a s) M T
  let out := FrontGridExecution.out (n:=n) P (l n a s) M T
  let R := FrontGridRate.rounds a s
  refine ⟨Tape a s, inferInstance, law a s, inferInstance,ask,fun w tr => readTask t (out w tr),
    DecisionAudit.decision_event P (l n a s) M T,
    fun h p => DecisionAudit.output_event P (l n a s) M T h (fun r => p (readTask t r)),?_⟩
  intro A hA
  have ev := FrontUpperMain.execution n a s ha ha2 hs A (allowed_bounded hA)
  have cc (w : Tape a s) :
      (addresses (observe ask R A w)).card = queryCount (observe ask R A w) := by
    let pol := FrontHistPolicy.policy (n:=n) P (l n a s) (FrontPrivatePath.tapeAt w)
      (FrontGridExecution.threshold M)
    exact distinct (FrontTwoBatch.causal pol T) (fun p => A p.1 p.2) trivial
  dsimp only
  rw [funext cc]
  refine ⟨ev.1,?_,ev.2.2.1 (fun r => Good A s t (readTask t r)),?_⟩
  · intro w
    rw [cc w]
    exact Nat.cast_le.mpr (ev.2.1 w).2
  · apply ev.2.2.2.trans (measureReal_mono ?_)
    intro w hw
    cases t with
    | value => exact hw.2
    | gap => exact hw.1
    | both => exact ⟨hw.2,hw.1⟩

#print axioms distinct
#print axioms grid
end
end Unified

