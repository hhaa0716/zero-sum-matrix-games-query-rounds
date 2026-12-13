import R5EvenZero

namespace PublicRounds
open Edge2 hiding mean avg
open Edge2.Advice Finset Real MeasureTheory Paper01 Paper01.Adaptive Paper01.PathCollision
open Paper01.ValueQueryModel Paper01.FirstReadNormalForm Paper01.Upper.IntervalSolver
open Paper01.FrontBitPay
open scoped Classical
noncomputable section
variable {n N h l m L d K R : ℕ} {s q a : ℝ}
open Filter
universe u


open Paper01.Upper.OutputMatch

/-- All dimensions where the promise is defined, all tapes, even off-path
histories. Unlike the loose lower-bound model, the budget is pathwise. -/
def Every (F : Partition K) (a s : ℝ) (R : ℕ) :=
  ∃ price : ℕ → ℝ, FrontBudget.ExponentBudget a price ∧
    ∀ n : ℕ, ∀ h : K ≤ n, ∃ (Ω : Type) (m : MeasurableSpace Ω), letI := m
      ∃ (μ : Measure Ω), IsProbabilityMeasure μ ∧
      ∃ (ask : Ω → Rule (Cell n) ℚ) (out : Ω → Transcript (Cell n) ℚ → Mix (Fin n)),
        (∀ u tr (p : List (Cell n) → Prop), MeasurableSet {w | p (ask w u tr)}) ∧
        (∀ tr (p : Mix (Fin n) → Prop), MeasurableSet {w | p (out w tr)}) ∧
        ∀ A : MatrixInput n, Promised (F n h) A →
        let cost := fun w => (addresses (observe ask R A w)).card
        let wins := {w | Secure s A (out w (observe ask R A w))}
        Measurable cost ∧ (∀ w, (cost w:ℝ) ≤ price n) ∧ MeasurableSet wins ∧ (2/3:ℝ) ≤ μ.real wins

theorem Every.forget {F : Partition K} (run : Every F a s R) : Loose.{0} F a s R := by
  obtain ⟨price,budget,path⟩ := run
  refine ⟨price,budget,Eventually.of_forall fun n h => ?_⟩
  obtain ⟨Ω,m,μ,hp,ask,out,_,_,ok⟩ := path n h
  let := m
  let := hp
  refine ⟨Ω,m,μ,hp,ask,out,?_⟩
  intro A ha
  obtain ⟨meas,bnd,ew,win⟩ := ok A ha
  let c := fun w => (addresses (observe ask R A w)).card
  have I : Integrable (fun w => (c w:ℝ)) μ := by
    apply Integrable.of_bound ((measurable_of_countable (fun z : ℕ => (z:ℝ))).comp
      meas).aestronglyMeasurable (price n)
    apply Eventually.of_forall
    intro w
    rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
    exact bnd w
  refine ⟨meas,I,?_,ew,win⟩
  · calc
      _ ≤ ∫ _ : Ω, price n ∂μ := integral_mono I (integrable_const _) bnd
      _ = price n := by simp

theorem ignore_every (F : Partition K) (hK : 0<K) (run : Unified.PathFeasible .binary .gap a s R) :
    Every F a s R := by
  obtain ⟨price,budget,path⟩ := run
  refine ⟨price,budget,fun n h => ?_⟩
  let : NeZero n := ⟨(hK.trans_le h).ne'⟩
  obtain ⟨Ω,m,μ,hp,ask,out,mq,mo,ok⟩ := path n
  let := m
  let := hp
  let read := fun w tr => upperModelStrategy (out w tr).2
  refine ⟨Ω,m,μ,hp,ask,read,mq,fun tr p => mo tr (fun x => p (upperModelStrategy x.2)),?_⟩
  intro A ha
  obtain ⟨meas,bnd,_,win⟩ := ok A ha.1
  refine ⟨meas,bnd,?_,?_⟩
  · exact by_cases_history (observe ask R A) (fun w tr => Secure s A (read w tr))
      (observed ask mq A R) (fun tr => mo tr (fun x => Secure s A (upperModelStrategy x.2)))
  · apply win.trans
    refine measureReal_mono ?_
    intro w hw
    exact gapSecure A (upperModelStrategy (out w (observe ask R A w)).1) _ hw


#print axioms Every.forget
#print axioms ignore_every

end
end PublicRounds

