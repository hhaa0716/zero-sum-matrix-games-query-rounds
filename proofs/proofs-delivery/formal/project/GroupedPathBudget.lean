import GroupedPathQueries
import GroupedMain
import BudgetMatch

/-! Full grouped-run costs on each fixed sequence of the same finite
outcomes used by the success theorem. Both the midpoint and the decision
to issue another stage of queries are taken from the preceding replies. -/
namespace Paper01.Upper.GroupedPathBudget
open Finset DenseStage GroupedParameters StageBudget
open scoped Classical
noncomputable section

variable {n : ℕ} [NeZero n]
abbrev Draws (n : ℕ) (a ξ : ℝ) := ∀ j, GroupedMain.Choices n a ξ j
abbrev Batch (n : ℕ) := Finset (Fin n × Fin n)

/-- A failed outer reply is absorbing. -/
def position (A : Matrix n) (a ξ : ℝ) (w : Draws n a ξ) : ℕ → DenseOuter.State n
  | 0 => some (IntervalSolver.initial (GroupedMain.initial n) (GroupedMain.initial n))
  | j+1 => GroupedOuter.step (GroupedMain.reply A a ξ) j (position A a ξ w j) (w j)

def stage (A : Matrix n) (a ξ : ℝ) (w : Draws n a ξ) (j : ℕ) : List (Batch n) :=
  match position A a ξ w j with
  | none => []
  | some b => GroupedPathQueries.stageTrace A a ξ j (IntervalSolver.midpoint b)
      (GroupedMain.base n _ _) (w j)

def trace (A : Matrix n) (a ξ : ℝ) (w : Draws n a ξ) : ℕ → List (Batch n)
  | 0 => []
  | j+1 => trace A a ξ w j ++ stage A a ξ w j

theorem stage_bounds (A : Matrix n) (a ξ : ℝ) (hξ : 0 < ξ) (hξ1 : ξ < 1)
    (w : Draws n a ξ) (j : ℕ) :
    let bs := stage A a ξ w j
    bs.length ≤ trialBatches 0 3 (κ a) j ∧
      (bs.map card).sum ≤ DenseSchedule.queryStage n (H a) a (κ a) ξ j := by
  unfold stage
  cases h : position A a ξ w j with
  | none => simp
  | some b =>
    have z := GroupedPathQueries.stageCount A a ξ hξ hξ1 j (IntervalSolver.midpoint b)
      (GroupedMain.base n _ _) (w j)
    exact ⟨by simpa only [trialBatches, steps, Nat.zero_add] using z.1.le, z.2⟩

theorem trace_bounds (A : Matrix n) (a ξ : ℝ) (hξ : 0 < ξ) (hξ1 : ξ < 1)
    (w : Draws n a ξ) (L : ℕ) :
    let bs := trace A a ξ w L
    bs.length ≤ ∑ j ∈ range L, trialBatches 0 3 (κ a) j ∧
      (bs.map card).sum ≤ ∑ j ∈ range L, DenseSchedule.queryStage n (H a) a (κ a) ξ j := by
  induction L with
  | zero => simp [trace]
  | succ j ih =>
    obtain ⟨hb,hq⟩ := stage_bounds A a ξ hξ hξ1 w j
    dsimp only at ih ⊢
    simp only [trace, List.length_append, List.map_append, List.sum_append, sum_range_succ]
    exact ⟨Nat.add_le_add ih.1 hb, Nat.add_le_add ih.2 hq⟩

def batchFactor (a : ℝ) : ℝ :=
  3*(Real.sqrt (κ a)+1) * (Real.sqrt (8/5) / (Real.sqrt (8/5)-1)) * Real.sqrt 8

/-- For every branch of the actual outer tree, including failed branches,
these bound its issued batches and entries. Repeated cells across different
batches are charged each time. -/
theorem actual_cost (A : Matrix n) (a s : ℝ) (ha : 0<a) (ha1 : a<1)
    (hs : 0<s) (hs1 : s<1) (w : Draws n a (allowance a s)) :
    let bs := trace A a (allowance a s) w (stages s hs)
    (bs.length:ℝ) ≤ batchFactor a / Real.sqrt s ∧
    ((bs.map card).sum:ℝ) ≤ DenseSchedule.queryCoefficient (H a) (κ a) *
      (n:ℝ)^(1+a) * s^(-(7/2:ℝ)) * (Real.log (2*(n:ℝ)/s))^2 := by
  obtain ⟨hξ,hξ1⟩ := allowance_range a hs hs1
  have h := trace_bounds A a (allowance a s) hξ hξ1 w (stages s hs)
  dsimp only at h ⊢
  constructor
  · calc
      _ ≤ ∑ j ∈ range (stages s hs), (trialBatches 0 3 (κ a) j:ℝ) := by exact_mod_cast h.1
      _ ≤ _ := by simpa only [batchFactor, Nat.cast_zero, Nat.cast_ofNat, zero_add] using
          rounded_batch_bound 0 3 hs hs1 (kappa_pos ha).le
  · calc
      _ ≤ ∑ j ∈ range (stages s hs),
          (DenseSchedule.queryStage n (H a) a (κ a) (allowance a s) j:ℝ) := by exact_mod_cast h.2
      _ ≤ _ := DenseSchedule.grouped_query_budget n (H a) (NeZero.pos n) ha.le ha1.le
          (kappa_pos ha).le hs hs1

/-- Success and both resource bounds use the same finite grouped trials.
The error tests refer to the actual final strategies and value estimate. -/
theorem grouped_bounds (hn : 1<n) (A : Matrix n) (unit : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (a s : ℝ) (ha : 0<a) (ha1 : a<1) (hs : 0<s) (hs1 : s<1) :
    GroupedMain.risk A a s hs ≤ 1/6 ∧
      ∀ w : Draws n a (allowance a s), let bs := trace A a (allowance a s) w (stages s hs)
        (bs.length:ℝ) ≤ batchFactor a / Real.sqrt s ∧
        ((bs.map card).sum:ℝ) ≤ DenseSchedule.queryCoefficient (H a) (κ a) *
          (n:ℝ)^(1+a)*s^(-(7/2:ℝ))*(Real.log (2*(n:ℝ)/s))^2 :=
  ⟨GroupedMain.failure_le hn A unit a s ha hs hs1, actual_cost A a s ha ha1 hs hs1⟩

/-- The exact envelope in the grouped branch bound obeys the same
subquadratic predicate as the lower theorem, with s fixed before n grows. -/
theorem envelope_subquadratic {a s : ℝ} (ha1 : a < 1) (hs : 0 < s) (hs1 : s < 1) :
    HiddenPath.RoundBound.Subquadratic (fun n =>
      DenseSchedule.queryCoefficient (H a) (κ a) * (n:ℝ)^(1+a) *
        s^(-(7/2:ℝ)) * (Real.log (2*(n:ℝ)/s))^2) := by
  let K := DenseSchedule.queryCoefficient (H a) (κ a) * s^(-(7/2:ℝ))
  let C := max 1 K
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have hb : 1 ≤ 2/s := (le_div_iff₀ hs).2 (by linarith)
  apply BudgetMatch.fixed_precision_subquadratic (a := a) (b := 2/s) (C := C) ha1 hb hC
  apply Filter.Eventually.of_forall
  intro n
  rw [show 2*(n:ℝ)/s = (2/s)*n by ring]
  calc
    _ = K * (n:ℝ)^(1+a) * (Real.log ((2/s)*n))^2 := by dsimp [K]; ring
    _ ≤ C * (n:ℝ)^(1+a) * (Real.log ((2/s)*n))^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right 1 K)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)) (sq_nonneg _)

#print axioms actual_cost
#print axioms grouped_bounds
#print axioms envelope_subquadratic
end
end Paper01.Upper.GroupedPathBudget
