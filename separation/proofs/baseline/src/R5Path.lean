import R5Minimum
import W4Main

namespace RoundBudget
open Real MeasureTheory Paper01 Paper01.FirstReadNormalForm BinaryReduction.WholeWindow
open scoped Classical
noncomputable section
variable {n R h L m : ℕ} {s p q a : ℝ} {D : InputClass} {task : Task}
open Paper01.Adaptive Paper01.PathCollision Paper01.ValueQueryModel Filter
variable {Q C : ℝ}

/-- A common pathwise model allowing a continuous tape for grid sampling.
The cap is enforced on every input and tape. All decisions are measurable,
including at histories that cannot occur on any allowed board. -/
def Path (n : ℕ) [NeZero n] (D : InputClass) (t : Task) (s : ℝ) (R : ℕ) (q : ℝ) :=
  ∃ (Ω : Type) (m : MeasurableSpace Ω), letI := m
    ∃ (μ : Measure Ω), IsProbabilityMeasure μ ∧
    ∃ (ask : Ω → Rule (Cell n) ℚ) (out : Ω → Transcript (Cell n) ℚ → Output t n),
      (∀ u h (p : List (Cell n) → Prop), MeasurableSet {w | p (ask w u h)}) ∧
      (∀ h (p : Output t n → Prop), MeasurableSet {w | p (out w h)}) ∧
      ∀ A : MatrixInput n, Allowed D A →
      let cost := fun w => (addresses (observe ask R A w)).card
      let wins := {w | Good A s t (out w (observe ask R A w))}
      Measurable cost ∧ (∀ w, (cost w:ℝ) ≤ q) ∧ MeasurableSet wins ∧ (2/3:ℝ) ≤ μ.real wins

variable [NeZero n]
theorem Path.mono (h : Path n D task s R q) (hQ : q ≤ Q) :
    Path n D task s R Q := by
  obtain ⟨Ω,m,μ,hp,ask,out,mq,mo,ok⟩ := h
  let := m
  refine ⟨Ω,m,μ,hp,ask,out,mq,mo,?_⟩
  intro A hA
  obtain ⟨cm,cc,wm,ww⟩ := ok A hA
  exact ⟨cm,fun w => (cc w).trans hQ,wm,ww⟩

theorem Path.model (h : Path n D task s R q) :
    admits n D task s R q := by
  obtain ⟨Ω,m,μ,hp,ask,out,_,_,ok⟩ := h
  let := m
  let := hp
  refine ⟨Ω,m,μ,hp,ask,out,?_⟩
  intro A hA
  obtain ⟨meas,bnd,mw,win⟩ := ok A hA
  let c := fun w => (addresses (observe ask R A w)).card
  have I : Integrable (fun w => (c w:ℝ)) μ := by
    apply Integrable.of_bound ((measurable_of_countable (fun z : ℕ => (z:ℝ))).comp
      meas).aestronglyMeasurable q
    apply Filter.Eventually.of_forall
    intro w
    rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
    exact bnd w
  refine ⟨meas,I,?_,mw,win⟩
  calc
    _ ≤ ∫ _ : Ω, q ∂μ := integral_mono I (integrable_const _) bnd
    _ = q := by simp

theorem finite_path (h : Bandit.Limited n D task s R q) :
    Path n D task s R q := by
  obtain ⟨Ω,fi,m,μ,hp,sg,ask,out,ok⟩ := h
  let := m
  let := fi
  let := sg
  refine ⟨Ω,m,μ,hp,ask,out,fun _ _ _ => (Set.toFinite _).measurableSet,
    fun _ _ => (Set.toFinite _).measurableSet,?_⟩
  intro A hA
  obtain ⟨cap,win⟩ := ok A hA
  refine ⟨measurable_of_countable _,fun w => ?_,(Set.toFinite _).measurableSet,win⟩
  dsimp only
  rw [(cap w).1]
  exact (cap w).2

theorem full_path (h : Complexity.Exact n D s R q) (t : Task) :
    Path n D t s R q := by
  apply finite_path
  by_cases ht : t=.value
  · subst t
    obtain ⟨Ω,fi,m,μ,prob,sg,ask,out,ok⟩ := h
    let := m
    let := fi
    let := sg
    let := prob
    refine ⟨Ω,fi,m,μ,prob,sg,ask,fun w tr => (out w tr).1,?_⟩
    intro A hA
    refine ⟨(ok A hA).1,le_trans (by norm_num : (2:ℝ)/3 ≤ 3/4) ?_⟩
    apply (ok A hA).2.trans
    exact measureReal_mono (fun w hw => hw.1)
  exact h.forget (by cases t <;> simp_all)

open FrontUpperSetup FrontUpperParameters FrontUpperBridge
set_option maxHeartbeats 1200000 in
theorem grid_path (D : InputClass) (t : Task) (a s : ℝ)
    (ha : 0<a) (ha2 : a≤1/2) (hs : 0<s) :
    Path n D t s (FrontGridRate.rounds a s) (FrontUpperSetup.paid n a s) := by
    let P := params n a s ha hs
    let M := FrontGridRate.intervals s
    let T := steps a s
    let ask := FrontGridExecution.rule (n:=n) P (l n a s) M T
    let out := FrontGridExecution.out (n:=n) P (l n a s) M T
    let R := FrontGridRate.rounds a s
    refine ⟨Tape a s, inferInstance, FrontUpperSetup.law a s, inferInstance,ask,
      fun w tr => readTask t (out w tr),
      Unified.DecisionAudit.decision_event P (l n a s) M T,
      fun h p => Unified.DecisionAudit.output_event P (l n a s) M T h (fun r => p (readTask t r)),?_⟩
    intro A hA
    have ev := FrontUpperMain.execution n a s ha ha2 hs A (allowed_bounded hA)
    have cc (w : Tape a s) :
        (addresses (observe ask R A w)).card = queryCount (observe ask R A w) := by
      let pol := FrontHistPolicy.policy (n:=n) P (l n a s) (FrontPrivatePath.tapeAt w)
        (FrontGridExecution.threshold M)
      exact Unified.distinct (BinaryReduction.FrontTwoBatch.causal pol T) (fun p => A p.1 p.2) trivial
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

#print axioms Path.model
#print axioms full_path
#print axioms grid_path

end
end RoundBudget

