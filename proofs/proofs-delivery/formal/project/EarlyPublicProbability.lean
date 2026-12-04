import GroupedEarlyLaw
import GroupedPrivateMain

/-! The original early-exit threshold loop, on a single tape whose law is
fixed across inputs. The local answer sets the next midpoint. Bounds are
given first at an arbitrary per-event allowance, then at the paper's
prescribed allowance. -/

namespace Paper01.Upper.EarlyPublicProbability
open MeasureTheory Finset DenseStage DenseStageAnswer DenseOuter GroupedParameters StageBudget
open scoped Classical
noncomputable section
variable {n : ℕ} [NeZero n]

def reply (A : Matrix n) (a ξ : ℝ) (j : ℕ) (v : ℝ) (w : GroupedMain.Choices n a ξ j) :
    Option (Reply n) :=
  let e := tolerance j
  let T := steps a e
  let L := potentialDepth n
  let δ := delta a e
  let st := GroupedStageLaw.leaf A v δ L T (H a) (survey n a e ξ) (GroupedMain.base n _ _) w
  GroupedEarlyExit.loop A st T (H a) v δ L T 0

theorem stage_failure (hn : 1<n) (A : Matrix n) (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (a ξ : ℝ) (ha : 0<a) (hξ : 0<ξ) (hξ1 : ξ<1) (j : ℕ) (v : ℝ) :
    ∑ w ∈ univ.filter (fun w => ¬Sound A v (tolerance j) (reply A a ξ j v w)),
      GroupedMain.law A a ξ j v w ≤ (steps a (tolerance j):ℝ) * ((H a:ℝ)+3)*ξ := by
  let e := tolerance j
  have he : 0 < e := div_pos (width_pos j) (by norm_num)
  have h := GroupedEarlyExit.stopped_bad_mass hn A hA v e a ξ he ha hξ hξ1
    (steps a e) (H a) (survey n a e ξ) rfl rfl (GroupedMain.base n (columns n a e ξ) (k n a e ξ))
    rfl rfl (empirical_entropy he hξ hξ1)
  rw [mul_assoc]
  apply le_trans _ h
  apply le_of_eq
  apply sum_congr
  · ext w
    exact ⟨fun hw => mem_filter.mpr ⟨mem_univ w,(mem_filter.mp hw).2⟩,
           fun hw => mem_filter.mpr ⟨mem_univ w,(mem_filter.mp hw).2⟩⟩
  · intro _ _
    rfl

def outcome (A : Matrix n) (a s ξ : ℝ) (hs : 0<s)
    (ω : Fin (stages s hs) → unitInterval) : DenseOuter.State n :=
  VaryingSeed.run (fun j b => GroupedPrivateMain.stage A a ξ j (mid b))
    (GroupedOuter.step (reply A a ξ)) (stages s hs) 0
    (some (IntervalSolver.initial (GroupedMain.initial n) (GroupedMain.initial n))) ω

theorem event_law (A : Matrix n) (a s ξ : ℝ) (hs : 0<s) (ev : DenseOuter.State n → Prop) :
    MeasurableSet {ω | ev (outcome A a s ξ hs ω)} ∧
      (GroupedPrivateMain.tapeLaw s hs).real {ω | ev (outcome A a s ξ hs ω)} =
        VaryingTree.probability (fun j b w => GroupedMain.law A a ξ j (mid b) w)
          (GroupedOuter.step (reply A a ξ)) ev (stages s hs) 0
          (some (IntervalSolver.initial (GroupedMain.initial n) (GroupedMain.initial n))) :=
  VaryingSeed.event_law (volume : Measure unitInterval)
    (fun j b w => GroupedMain.law A a ξ j (mid b) w)
    (fun j b => GroupedPrivateMain.stage A a ξ j (mid b)) (GroupedOuter.step (reply A a ξ))
    ev (fun j b w => (GroupedPrivateMain.stage_atom A a ξ j (mid b) w).1)
    (fun j b w => (GroupedPrivateMain.stage_atom A a ξ j (mid b) w).2)
    (stages s hs) 0 (some (IntervalSolver.initial (GroupedMain.initial n) (GroupedMain.initial n)))

private theorem finite_run {X Z : Type*} {S : ℕ → Type*} [∀ j, Fintype (S j)]
    (sample : (j : ℕ) → X → Z → S j) (step : (j : ℕ) → X → S j → X)
    (len t : ℕ) (x : X) : (Set.range (VaryingSeed.run sample step len t x)).Finite := by
  induction len generalizing t x with
  | zero =>
    refine (Set.finite_singleton x).subset ?_
    rintro _ ⟨ω,rfl⟩
    rfl
  | succ len ih =>
    let U (w : S t) := Set.range (VaryingSeed.run sample step len (t+1) (step t x w))
    have hu : (⋃ w : S t, U w).Finite := Set.finite_iUnion (fun w => ih (t+1) (step t x w))
    apply hu.subset
    rintro _ ⟨ω,rfl⟩
    exact Set.mem_iUnion.mpr ⟨sample t x (ω 0), ⟨fun i => ω i.succ, rfl⟩⟩

theorem finite_range (A : Matrix n) (a s ξ : ℝ) (hs : 0<s) :
    (Set.range (outcome A a s ξ hs)).Finite :=
  finite_run _ _ _ _ _

theorem failure_bound (hn : 1<n) (A : Matrix n) (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (a s ξ : ℝ) (ha : 0<a) (hs : 0<s) (hξ : 0<ξ) (hξ1 : ξ<1) :
    (GroupedPrivateMain.tapeLaw s hs).real {ω | unsuccessful A s (outcome A a s ξ hs ω)} ≤
      ∑ j ∈ range (stages s hs), (steps a (tolerance j):ℝ)*((H a:ℝ)+3)*ξ := by
  rw [(event_law A a s ξ hs (unsuccessful A s)).2]
  apply VaryingTree.first_failure (good := valid A) _ _
    (fun j b w => GroupedMain.law_nonneg A a ξ j (mid b) w)
    (fun j b => GroupedMain.law_total A a ξ j (mid b)) _ _ _
    (fun j _ => mul_nonneg (by positivity) hξ.le)
  · intro j _ st sound
    cases st with
    | none => contradiction
    | some b =>
      apply le_trans _ (stage_failure hn A hA a ξ ha hξ hξ1 j (mid (some b)))
      apply sum_le_sum_of_subset_of_nonneg
      · intro w hw
        exact mem_filter.mpr ⟨mem_univ _,fun good => (mem_filter.mp hw).2 (update_valid sound good)⟩
      · exact fun w _ _ => GroupedMain.law_nonneg A a ξ _ _ w
  · intro st sound
    cases st with
    | none => contradiction
    | some b => exact not_not_intro (IntervalSolver.output_guarantee sound.1
        (sound.2.trans_le (stopped hs)))
  · exact ⟨IntervalSolver.sound_initial hA _ _, by simp [IntervalSolver.width,IntervalSolver.initial,StageBudget.width]⟩

theorem success_probability (hn : 1<n) (A : Matrix n) (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (a s : ℝ) (ha : 0<a) (hs : 0<s) (hs1 : s<1) :
    let ξ := allowance a s
    MeasurableSet {ω | ¬unsuccessful A s (outcome A a s ξ hs ω)} ∧
      5/6 ≤ (GroupedPrivateMain.tapeLaw s hs).real {ω | ¬unsuccessful A s (outcome A a s ξ hs ω)} := by
  let ξ := allowance a s
  let bad := {ω | unsuccessful A s (outcome A a s ξ hs ω)}
  have hm : MeasurableSet bad := (event_law A a s ξ hs _).1
  obtain ⟨hp, hlt⟩ := allowance_range a hs hs1
  have bound : (GroupedPrivateMain.tapeLaw s hs).real bad ≤ 1/6 :=
    (failure_bound hn A hA a s ξ ha hs hp hlt).trans (failure_sum ha hs hs1)
  change MeasurableSet badᶜ ∧ 5/6 ≤ (GroupedPrivateMain.tapeLaw s hs).real badᶜ
  exact ⟨hm.compl, by rw [probReal_compl_eq_one_sub hm]; linarith⟩

#print axioms finite_range
#print axioms event_law
#print axioms failure_bound
#print axioms success_probability
end
end Paper01.Upper.EarlyPublicProbability
