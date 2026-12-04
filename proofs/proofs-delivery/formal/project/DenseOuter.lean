import DenseTrialPaths
import VaryingTree
import IntervalSolver

/-! Full randomized dense algorithm of §4 in its finite weighted branch
model. The output of each actual capped threshold trial changes the next
midpoint and retains its row or column strategy. A failed trial terminates
the run. The bounds on the raw sample counts can be checked before reading
any entries and do not depend on unobserved payoffs. -/
namespace Paper01.Upper.DenseOuter

open Finset DenseStage DenseStageAnswer DenseTrialOutcome DenseTrialPaths
open scoped Classical
noncomputable section

variable {n : ℕ} [NeZero n]

abbrev Bracket (n : ℕ) := IntervalSolver.State (Fin n) (Fin n)
abbrev State (n : ℕ) := Option (Bracket n)

def mid : State n → ℝ
  | some b => IntervalSolver.midpoint b
  | none => 0

abbrev Choices (n : ℕ) (a : ℝ) (K N k : ℕ → ℕ) (j : ℕ) :=
  Path n (K j) (N j) (k j) (innerSteps (StageBudget.tolerance j) a)

def weight (A : Matrix n) (a : ℝ) (K N k : ℕ → ℕ) (j : ℕ) (x : State n)
    (w : Choices n a K N k j) : ℝ := pathMass A (mid x) (StageBudget.tolerance j) a w

/-- Failed outer states are absorbing. A valid local strategy is carried
as an actual simplex element into the next value bracket. -/
def update (b : Bracket n) : Option (DenseStageAnswer.Reply n) → State n
  | none => none
  | some (.inl x) =>
    if h : x ∈ stdSimplex ℝ (Fin n) then some (IntervalSolver.update b (.inl ⟨x,h⟩)) else none
  | some (.inr y) =>
    if h : y ∈ stdSimplex ℝ (Fin n) then some (IntervalSolver.update b (.inr ⟨y,h⟩)) else none

def advance (A : Matrix n) (a : ℝ) (K N k : ℕ → ℕ) (j : ℕ) (x : State n)
    (w : Choices n a K N k j) : State n :=
  x.bind fun b => update b (pathReply A (mid x) (StageBudget.tolerance j) a w)

def valid (A : Matrix n) (j : ℕ) : State n → Prop
  | some b => IntervalSolver.sound A b ∧ IntervalSolver.width b = StageBudget.width j
  | none => False

def unsuccessful (A : Matrix n) (s : ℝ) : State n → Prop
  | none => True
  | some b => ¬(IntervalSolver.fullGap A b.row b.col ≤ s ∧
      |IntervalSolver.midpoint b - IntervalSolver.gameValue A| ≤ s/2)

omit [NeZero n] in
theorem update_valid {A : Matrix n} {b : Bracket n} {j : ℕ}
    (hg : valid A j (some b)) {reply : Option (DenseStageAnswer.Reply n)}
    (hr : Sound A (mid (some b)) (StageBudget.tolerance j) reply) :
    valid A (j+1) (update b reply) := by
  obtain ⟨r, rfl, hr⟩ := hr
  have e : IntervalSolver.error b = StageBudget.tolerance j := by
    unfold IntervalSolver.error StageBudget.tolerance
    rw [hg.2]
  cases r with
  | inl x =>
    obtain ⟨hx, hl⟩ := hr
    change x ∈ stdSimplex ℝ (Fin n) at hx
    rw [update, dif_pos hx]
    constructor
    · apply IntervalSolver.update_sound hg.1
      change ∀ j, IntervalSolver.midpoint b - IntervalSolver.error b ≤ _
      rw [e]
      exact hl
    · rw [IntervalSolver.update_width, hg.2, StageBudget.width_succ]
  | inr y =>
    obtain ⟨hy, hu⟩ := hr
    change y ∈ stdSimplex ℝ (Fin n) at hy
    rw [update, dif_pos hy]
    constructor
    · apply IntervalSolver.update_sound hg.1
      change ∀ i, _ ≤ IntervalSolver.midpoint b + IntervalSolver.error b
      rw [e]
      exact hu
    · rw [IntervalSolver.update_width, hg.2, StageBudget.width_succ]

def probability (A : Matrix n) (s : ℝ) (hs : 0 < s) (a : ℝ) (K N k : ℕ → ℕ)
    (x y : IntervalSolver.Mix (Fin n)) : ℝ :=
  VaryingTree.probability (weight A a K N k) (advance A a K N k) (unsuccessful A s)
    (StageBudget.stages s hs) 0 (some (IntervalSolver.initial x y))

/-- Section 4 upper-bound success guarantee for the actual selected LP
strategies with the indicated numeric sample quotas. No equilibrium or
local correctness assumption is made about any trial. -/
theorem failure_bound (A : Matrix n) (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (s : ℝ) (hs : 0 < s) (a ξ : ℝ) (ha : 0 < a) (hξ : 0 < ξ) (hξ1 : ξ < 1)
    (K N k : ℕ → ℕ) (x y : IntervalSolver.Mix (Fin n))
    (entropy : ∀ j < StageBudget.stages s hs,
      (Paper01.DrawCounts.netSize n (StageBudget.tolerance j/16):ℝ) * Real.log n - Real.log ξ ≤
        (K j:ℝ)*((K j:ℝ)/n))
    (quotas : ∀ j < StageBudget.stages s hs,
      N j = Paper01.DrawCounts.columnDraws n
        (Paper01.DrawCounts.netSize n (StageBudget.tolerance j/16))
        ((2:ℝ)^clippingExponent n a) (StageBudget.tolerance j/16) ξ)
    (empirical : ∀ j < StageBudget.stages s hs,
      Real.log (2*(n:ℝ)/ξ) ≤ 2*((k j+1:ℕ):ℝ)*(StageBudget.tolerance j/16)^2) :
    probability A s hs a K N k x y ≤
      ∑ j ∈ range (StageBudget.stages s hs), (1 + 3*(innerSteps (StageBudget.tolerance j) a:ℝ))*ξ := by
  unfold probability
  apply VaryingTree.first_failure (weight A a K N k) (advance A a K N k)
    (fun j b w => mass_nonneg A (mid b) (StageBudget.tolerance j) a w)
    (fun j b => mass_total A (mid b) (StageBudget.tolerance j) a (K j) (N j) (k j))
    (valid A) (unsuccessful A s) (StageBudget.stages s hs)
    (fun j => (1 + 3*(innerSteps (StageBudget.tolerance j) a:ℝ))*ξ) (fun _ _ => by positivity)
  · intro j hj st hst
    cases st with
    | none => exact False.elim hst
    | some b =>
      let e := StageBudget.tolerance j
      have he : 0 < e := div_pos (StageBudget.width_pos j) (by norm_num)
      have law := decision_failure A hA (IntervalSolver.midpoint b) e a ξ he ha hξ hξ1 (K j)
        (base n (N j) (k j)) (entropy j hj) (quotas j hj) (empirical j hj)
      rw [← bad_mass_eq A (IntervalSolver.midpoint b) e a (K j) (N j) (k j)] at law
      apply le_trans _ law
      apply sum_le_sum_of_subset_of_nonneg
      · intro w hw
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        intro hold
        apply (mem_filter.mp hw).2
        exact update_valid hst hold
      · intro w _ _
        exact mass_nonneg A (IntervalSolver.midpoint b) e a w
  · intro st hst
    cases st with
    | none => exact False.elim hst
    | some b =>
      have w : IntervalSolver.width b ≤ s := by
        calc
          _ = StageBudget.width (StageBudget.stages s hs) := hst.2
          _ ≤ s := StageBudget.stopped hs
      exact not_not_intro (IntervalSolver.output_guarantee hst.1 w)
  · exact ⟨IntervalSolver.sound_initial hA x y,
      by simp [IntervalSolver.width, IntervalSolver.initial, StageBudget.width]⟩

#print axioms failure_bound
end
end Paper01.Upper.DenseOuter
