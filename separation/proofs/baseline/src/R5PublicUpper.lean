import R5PublicModel
import Edge2Reward
import RoundTheorems

namespace PublicRounds
open Edge2 hiding mean avg
open Edge2.Advice Finset Real MeasureTheory Paper01 Paper01.Adaptive Paper01.PathCollision
open Paper01.ValueQueryModel Paper01.FirstReadNormalForm Paper01.Upper.IntervalSolver
open Paper01.FrontBitPay
open scoped Classical
noncomputable section
variable {n N h l m L d K R : ℕ} {s q a : ℝ}

open Filter BinaryReduction.WholeWindow Paper01.Upper.OutputMatch
variable {Ω : Type} [MeasurableSpace Ω]

theorem by_cases_history {X : Type} [Countable X] (f : Ω → X) (P : Ω → X → Prop)
    (h : ∀ Q : X → Prop, MeasurableSet {w | Q (f w)})
    (g : ∀ x, MeasurableSet {w | P w x}) : MeasurableSet {w | P w (f w)} := by
  have eq : {w | P w (f w)} = ⋃ x, ({w | f w=x} ∩ {w | P w x}) := by
    ext w
    simp
  rw [eq]
  exact MeasurableSet.iUnion (fun x => (h (fun y => y=x)).inter (g x))

theorem observed (ask : Ω → Rule (Cell n) ℚ)
    (h : ∀ u tr (P : List (Cell n) → Prop), MeasurableSet {w | P (ask w u tr)})
    (A : MatrixInput n) (k : ℕ) :
    ∀ P : Transcript (Cell n) ℚ → Prop, MeasurableSet {w | P (observe ask k A w)} := by
  induction k with
  | zero =>
    intro P
    by_cases p : P [] <;> simp [observe,Adaptive.run,p]
  | succ k ih =>
    intro P
    exact by_cases_history (observe ask k A)
      (fun w tr => P (((ask w k tr).map (fun c => (c,A c.1 c.2))) :: tr)) ih
      (fun tr => h k tr (fun xs => P ((xs.map (fun c => (c,A c.1 c.2))) :: tr)))

theorem ignore (hK : 0<K) (run : Unified.PathFeasible .binary .gap a s R) :
    Feasible.{0} hK a s R := by
  obtain ⟨price,budget,path⟩ := run
  refine ⟨price,budget,Eventually.of_forall (fun n h => ?_)⟩
  let : NeZero n := ⟨(hK.trans_le h).ne'⟩
  obtain ⟨Ω,m,μ,hp,ask,out,mq,mo,ok⟩ := path n
  let := m
  let := hp
  let read := fun w tr => upperModelStrategy (out w tr).2
  refine ⟨Ω,m,μ,hp,ask,read,?_⟩
  intro A ha
  obtain ⟨meas,bnd,_,win⟩ := ok A ha.1
  let c := fun w => (addresses (observe ask R A w)).card
  have I : Integrable (fun w => (c w:ℝ)) μ := by
    apply Integrable.of_bound ((measurable_of_countable (fun z : ℕ => (z:ℝ))).comp
      meas).aestronglyMeasurable (price n)
    apply Eventually.of_forall
    intro w
    rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
    exact bnd w
  refine ⟨meas,I,?_,?_,?_⟩
  · calc
      _ ≤ ∫ _ : Ω, price n ∂μ := integral_mono I (integrable_const _) bnd
      _ = price n := by simp
  · exact by_cases_history (observe ask R A) (fun w tr => Secure s A (read w tr))
      (observed ask mq A R) (fun tr => mo tr (fun x => Secure s A (upperModelStrategy x.2)))
  · apply win.trans
    refine measureReal_mono ?_
    intro w hw
    exact gapSecure A (upperModelStrategy (out w (observe ask R A w)).1) _ hw

#print axioms observed
#print axioms ignore
end
end PublicRounds

