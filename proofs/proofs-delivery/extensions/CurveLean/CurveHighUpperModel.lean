import CurveHighUpperCost
import FrontUpperMain
import DiagAlgorithm

namespace Paper01.CurveHighUpperModel
open Filter MeasureTheory Adaptive PathCollision ValueQueryModel BinaryReduction WholeWindow
open FrontUpperParameters FrontUpperSetup
noncomputable section

def Available (n : ℕ) [NeZero n] (D : InputClass) (t : Task) (s : ℝ) (R Q : ℕ) : Prop :=
  ∃ (Ω : Type) (m : MeasurableSpace Ω), letI := m
    ∃ μ : Measure Ω, IsProbabilityMeasure μ ∧ DiagAlgorithm.HardAlgorithm (n:=n) μ D t s R Q

theorem finite (n : ℕ) [NeZero n] {a s : ℝ} (ha : 0<a) (ha1 : a≤1/2) (hs : 0<s)
    (D : InputClass) (t : Task) :
    Available n D t s (FrontGridRate.rounds a s) (paid n a s) := by
  let P := params n a s ha hs
  let M := FrontGridRate.intervals s
  let T := steps a s
  let ask := FrontGridExecution.rule (n:=n) P (l n a s) M T
  let out := FrontGridExecution.out (n:=n) P (l n a s) M T
  let R := FrontGridRate.rounds a s
  let Q := paid n a s
  let μ := law a s
  refine ⟨Tape a s,inferInstance,μ,inferInstance,ask,fun w tr => FrontUpperBridge.readTask t (out w tr),?_⟩
  intro A hA
  have okA : Allowed .rational A := allowed_bounded hA
  obtain ⟨hm,hp,meas,succ⟩ := FrontUpperMain.execution n a s ha ha1 hs A okA
  let cost (w : Tape a s) := queryCount (observe ask R A w)
  have bill (w) : cost w ≤ Q := (hp w).2
  have integ : Integrable (fun w => (cost w:ℝ)) μ := by
    apply Integrable.of_bound ((measurable_of_countable (fun i : ℕ => (i:ℝ))).comp hm).aestronglyMeasurable (Q:ℝ)
    apply Filter.Eventually.of_forall
    intro w
    change ‖(cost w:ℝ)‖ ≤ (Q:ℝ)
    rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (bill w)
  refine ⟨bill,hm,integ,?_,?_,?_⟩
  · calc
      _ ≤ ∫ _ : Tape a s, (Q:ℝ) ∂μ := integral_mono integ (integrable_const _) (fun w => Nat.cast_le.mpr (bill w))
      _ = _ := by simp [μ,Q]
  · exact meas (fun r => Good A s t (FrontUpperBridge.readTask t r))
  · apply succ.trans (measureReal_mono ?_)
    intro w hw
    cases t with
    | value => exact hw.2
    | gap => exact hw.1
    | both => exact ⟨hw.2,hw.1⟩

theorem upper :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (f : ℝ),
      128*Real.log (Real.log n) ≤ f → f ≤ Real.log n →
      ∃ R Q : ℕ, (∀ D t, Available n D t (1/Real.log n) R Q) ∧
        (R:ℝ) ≤ 1548*(Real.log n/Real.sqrt f) ∧ (Q:ℝ) ≤ n*Real.exp f := by
  filter_upwards [CurveHighUpperCost.estimate,CurveHighUpperSchedule.bounds] with n cr sch
  intro _ f low high
  obtain ⟨ha,ha1,hs,_⟩ := sch f low high
  obtain ⟨hr,hq⟩ := cr f low high
  exact ⟨_,_,fun D t => finite n ha ha1 hs D t,hr,hq⟩

#print axioms upper
end
end Paper01.CurveHighUpperModel
