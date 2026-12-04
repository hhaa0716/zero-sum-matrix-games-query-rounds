import GroupedPrivateTrial
import GroupedMain
import VaryingSeed

/-! The entire near-linear algorithm uses a product of standard uniforms
which is fixed across all input matrices. The threshold at the next stage is
the midpoint from the actual preceding reply. The final event checks both
payoff guarantees and the value estimate for those returned strategies. -/
namespace Paper01.Upper.GroupedPrivateMain
open MeasureTheory DenseStage DenseOuter GroupedParameters StageBudget
open scoped Classical
noncomputable section
variable {n : ℕ} [NeZero n]

def stage (A : Matrix n) (a ξ : ℝ) (j : ℕ) (v : ℝ) (u : unitInterval) :
    GroupedMain.Choices n a ξ j :=
  let e := tolerance j
  GroupedPrivateTrial.stage A (steps a e) (H a) (survey n a e ξ) v (delta a e)
    (potentialDepth n) (GroupedMain.base n _ _) u

theorem stage_atom (A : Matrix n) (a ξ : ℝ) (j : ℕ) (v : ℝ) (w : GroupedMain.Choices n a ξ j) :
    MeasurableSet {u | stage A a ξ j v u = w} ∧
      (volume : Measure unitInterval).real {u | stage A a ξ j v u = w} = GroupedMain.law A a ξ j v w :=
  GroupedPrivateTrial.stage_atom A _ _ _ v _ (η n a (tolerance j)) _ (clippingExponent n a) _ w

def outcome (A : Matrix n) (a s : ℝ) (hs : 0<s)
    (ω : Fin (stages s hs) → unitInterval) : DenseOuter.State n :=
  let ξ := allowance a s
  VaryingSeed.run (fun j b => stage A a ξ j (mid b))
    (GroupedOuter.step (GroupedMain.reply A a ξ)) (stages s hs) 0
    (some (IntervalSolver.initial (GroupedMain.initial n) (GroupedMain.initial n))) ω

def tapeLaw (s : ℝ) (hs : 0<s) : Measure (Fin (stages s hs) → unitInterval) :=
  Measure.pi (fun _ : Fin (stages s hs) => (volume : Measure unitInterval))

instance (s : ℝ) (hs : 0<s) : IsProbabilityMeasure (tapeLaw s hs) := by unfold tapeLaw; infer_instance

theorem outcome_law (A : Matrix n) (a s : ℝ) (hs : 0<s) :
    MeasurableSet {ω | unsuccessful A s (outcome A a s hs ω)} ∧
      (tapeLaw s hs).real {ω | unsuccessful A s (outcome A a s hs ω)} = GroupedMain.risk A a s hs := by
  let ξ := allowance a s
  exact VaryingSeed.event_law (volume : Measure unitInterval)
    (fun j b w => GroupedMain.law A a ξ j (mid b) w)
    (fun j b => stage A a ξ j (mid b)) (GroupedOuter.step (GroupedMain.reply A a ξ))
    (unsuccessful A s) (fun j b w => (stage_atom A a ξ j (mid b) w).1)
    (fun j b w => (stage_atom A a ξ j (mid b) w).2)
    (stages s hs) 0 (some (IntervalSolver.initial (GroupedMain.initial n) (GroupedMain.initial n)))

theorem failure_le (hn : 1<n) (A : Matrix n) (unit : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (a s : ℝ) (ha : 0<a) (hs : 0<s) (hs1 : s<1) :
    (tapeLaw s hs).real {ω | unsuccessful A s (outcome A a s hs ω)} ≤ 1/6 :=
  (outcome_law A a s hs).2.le.trans (GroupedMain.failure_le hn A unit a s ha hs hs1)

theorem success_probability (hn : 1<n) (A : Matrix n) (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (a s : ℝ) (ha : 0<a) (hs : 0<s) (hs1 : s<1) :
    MeasurableSet {ω | ¬unsuccessful A s (outcome A a s hs ω)} ∧
    5/6 ≤ (Measure.pi (fun _ : Fin (stages s hs) => (volume : Measure unitInterval))).real
      {ω | ¬unsuccessful A s (outcome A a s hs ω)} := by
  let bad := {ω | unsuccessful A s (outcome A a s hs ω)}
  have hlaw := outcome_law A a s hs
  change MeasurableSet bad ∧ (tapeLaw s hs).real bad = GroupedMain.risk A a s hs at hlaw
  change MeasurableSet badᶜ ∧ 5/6 ≤ (tapeLaw s hs).real badᶜ
  refine ⟨hlaw.1.compl, ?_⟩
  rw [probReal_compl_eq_one_sub hlaw.1, hlaw.2]
  linarith [GroupedMain.failure_le hn A hA a s ha hs hs1]

#print axioms success_probability 
#print axioms stage_atom
#print axioms failure_le
end
end Paper01.Upper.GroupedPrivateMain
