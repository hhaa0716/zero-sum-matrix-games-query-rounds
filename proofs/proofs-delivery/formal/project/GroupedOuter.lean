import DenseOuter
import GroupedParameters

/-! Adaptive composition of the §5 grouped threshold trials. The local branch
law and returned strategy both depend on the actual midpoint reached through
previous replies. A failed reply sends the execution to an absorbing state. -/
namespace Paper01.Upper.GroupedOuter
open Finset DenseStage DenseStageAnswer DenseOuter GroupedParameters StageBudget
open scoped Classical
noncomputable section

variable {n : ℕ} [NeZero n] {S : ℕ → Type*} [∀ j, Fintype (S j)]

def step (out : ∀ j, ℝ → S j → Option (Reply n)) (j : ℕ)
    (x : DenseOuter.State n) (w : S j) : DenseOuter.State n :=
  x.bind fun b => DenseOuter.update b (out j (mid x) w)

def failure (A : Matrix n) (s : ℝ) (hs : 0 < s)
    (law : ∀ j, ℝ → S j → ℝ) (out : ∀ j, ℝ → S j → Option (Reply n))
    (x y : IntervalSolver.Mix (Fin n)) : ℝ :=
  VaryingTree.probability (fun j b w => law j (mid b) w) (step out) (unsuccessful A s)
    (stages s hs) 0 (some (IntervalSolver.initial x y))

/-- The summed confidence budget is charged only at reachable good prefixes.
No independence between successive trial outcomes or thresholds is required. -/
theorem failure_bound (A : Matrix n) (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (a s : ℝ) (ha : 0 < a) (hs : 0 < s) (hs1 : s < 1)
    (law : ∀ j, ℝ → S j → ℝ) (out : ∀ j, ℝ → S j → Option (Reply n))
    (hnonneg : ∀ j v w, 0 ≤ law j v w) (hnormal : ∀ j v, ∑ w, law j v w = 1)
    (localFailure : ∀ j < stages s hs, ∀ v : ℝ,
      ∑ w ∈ univ.filter (fun w => ¬Sound A v (tolerance j) (out j v w)), law j v w ≤
        (steps a (tolerance j):ℝ) * ((H a:ℝ)+3)*allowance a s)
    (x y : IntervalSolver.Mix (Fin n)) :
    failure A s hs law out x y ≤ 1/6 := by
  have hξ := (allowance_range a hs hs1).1
  refine le_trans ?_ (failure_sum ha hs hs1)
  apply VaryingTree.first_failure (good := valid A) _ _
    (fun j b w => hnonneg j (mid b) w) (fun j b => hnormal j (mid b)) _ _ _
    (fun j _ => by positivity)
  · intro j hj st hst
    cases st with
    | none => contradiction
    | some b =>
      apply le_trans _ (localFailure j hj (mid (some b)))
      apply sum_le_sum_of_subset_of_nonneg
      · intro w hw
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        intro hr
        exact (mem_filter.mp hw).2 (update_valid hst hr)
      · exact fun w _ _ => hnonneg _ _ _
  · intro st hst
    cases st with
    | none => contradiction
    | some b =>
      exact not_not_intro (IntervalSolver.output_guarantee hst.1 (hst.2.trans_le (stopped hs)))
  · exact ⟨IntervalSolver.sound_initial hA x y,
      by simp [IntervalSolver.width, IntervalSolver.initial, StageBudget.width]⟩

#print axioms failure_bound
end
end Paper01.Upper.GroupedOuter
