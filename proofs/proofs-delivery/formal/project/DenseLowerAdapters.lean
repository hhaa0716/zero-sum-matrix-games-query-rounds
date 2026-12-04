import DenseQueryUpper
import DenseLowerMatch
import CostPadding

/-! The actual dense private-tape solver satisfies the marginal output tests
of §8. Each marginal is measurable because each fixed-input random run is a
finite branching tree, even when the predicate on its terminal states is
arbitrary. This is proved separately from the inclusion of the joint success
event. A single final dummy batch makes the cost measurable and integrable. -/
namespace Paper01.Upper.DenseLowerAdapters
open MeasureTheory HiddenPath.Search Paper01.Adaptive Paper01.PathCollision
open Paper01.ValueQueryModel Paper01.SearchQueryModel DenseMainSeed DenseBasicSchedule
open DenseExplicit StageBudget OutputMatch IntervalSolver SparseMatching
open scoped Classical
noncomputable section

variable {n : ℕ} [NeZero n]

/-- Every event testing the final state has measurable preimage for this
specific constructive distribution on private tapes. -/
theorem outcome_event (A : DenseStage.Matrix n) (s : ℝ) (hs : 0 < s)
    (P : DenseOuter.State n → Prop) :
    MeasurableSet {w | P (outcome A s hs w)} := by
  let ξ := allowance s hs
  exact (VaryingSeed.event_law (volume : Measure unitInterval)
    (DenseOuter.weight A (1/4) (rows n ξ) (columns n ξ) (empirical n ξ)) (sample A ξ)
    (DenseOuter.advance A (1/4) (rows n ξ) (columns n ξ) (empirical n ξ)) P
    (fun j x z => (DenseUniformPath.stage_atom A (DenseOuter.mid x) (tolerance j) (1/4) z).1)
    (fun j x z => (DenseUniformPath.stage_atom A (DenseOuter.mid x) (tolerance j) (1/4) z).2)
    (stages s hs) 0 (some (initial (DenseMain.initial n) (DenseMain.initial n)))).1

def decode (z : DenseOuter.State n) : DenseOuter.Bracket n :=
  z.getD (initial (DenseMain.initial n) (DenseMain.initial n))

/-- This theorem exposes the very same timestamped rule, two mixed strategy
outputs and value estimate for every matrix in the unit cube. Abort is mapped
to fixed legal strategies. A positive dimension supplies the dummy cell. -/
theorem performance (s : ℝ) (hs : 0 < s) :
    let T := batches s hs + 1
    let Q := queries s hs n (allowance s hs)
    ∃ (ask : Seeds s hs → Rule (Cell n) ℚ) (row col : Seeds s hs → RowOutput n)
      (estimate : Seeds s hs → Transcript (Cell n) ℚ → ℝ),
      ∀ A : MatrixInput n, (∀ i j, A i j ∈ Set.Icc (0:ℚ) 1) →
      let tr := observe ask T A
      Performance (law s hs) ask T A Q {w | OrdinaryNash (fun i j => (A i j : ℝ))
        (row w (tr w)) (col w (tr w)) s} ∧
      Performance (law s hs) ask T A Q {w | |estimate w (tr w) - gameValue (fun i j => (A i j : ℝ))| ≤ s} := by
  let T := batches s hs
  let Q := queries s hs n (allowance s hs)
  obtain ⟨ask,out,h⟩ := DenseQueryUpper.realized (n := n) s hs
  let dummy : Cell n := (0,0)
  let row (z : DenseOuter.State n) := lowerModelStrategy (decode z).row
  let col (z : DenseOuter.State n) := lowerModelStrategy (decode z).col
  let estimate (z : DenseOuter.State n) := midpoint (decode z)
  let rule (w) := CostPadding.paddedRule dummy T Q (ask w)
  let state (w) := CostPadding.paddedOut (out w)
  refine ⟨rule, fun w tr => row (state w tr), fun w tr => col (state w tr),
    fun w tr => estimate (state w tr), ?_⟩
  intro A hA
  let Ar : DenseStage.Matrix n := fun i j => A i j
  have unit (i j : Fin n) : Ar i j ∈ Set.Icc (0:ℝ) 1 := by
    change 0 ≤ (A i j : ℝ) ∧ (A i j : ℝ) ≤ 1
    exact ⟨by exact_mod_cast (hA i j).1, by exact_mod_cast (hA i j).2⟩
  have realRun := h (fun p => A p.1 p.2) unit
  have cost := CostPadding.tape_cost (law s hs) dummy T Q ask (fun _ p => A p.1 p.2) realRun.2.1
  let successSet := success Ar s hs
  have Pgood := success_probability Ar unit s hs
  have joint (P : DenseOuter.State n → Prop) (fromGood : ∀ z, ¬ DenseOuter.unsuccessful Ar s z → P z) :
      Performance (law s hs) rule (T+1) A Q {w | P (state w (observe rule (T+1) A w))} := by
    have eq (w) : state w (observe rule (T+1) A w) = outcome Ar s hs w :=
      (CostPadding.padded_output dummy T Q (ask w) (fun _ p => A p.1 p.2) (out w)).trans (realRun.1 w)
    have eventEq : {w | P (state w (observe rule (T+1) A w))} = {w | P (outcome Ar s hs w)} := by
      ext w; simp only [Set.mem_ofPred_eq, eq]
    have subset : successSet ⊆ {w | P (outcome Ar s hs w)} := fun w hw => fromGood _ hw
    refine ⟨cost.1,cost.2.1,cost.2.2.le,?_,?_⟩
    · rw [eventEq]
      exact outcome_event Ar s hs P
    · rw [eventEq]
      exact (by norm_num : (2/3:ℝ) ≤ 5/6).trans (Pgood.2.trans (measureReal_mono subset))
  constructor
  · apply joint (fun z => OrdinaryNash Ar (row z) (col z) s)
    intro z hz
    cases z with
    | none => exact (hz trivial).elim
    | some b =>
      have hh := not_not.mp hz
      exact fullGap_implies_ordinary Ar b.row b.col s hh.1
  · apply joint (fun z => |estimate z - gameValue Ar| ≤ s)
    intro z hz
    cases z with
    | none => exact (hz trivial).elim
    | some b =>
      have hh := not_not.mp hz
      exact hh.2.trans (by linarith)

/-- Exactly the lower bound's native structures, with a common rule,
common private probability space, and unchanged query budget for both tasks. -/
theorem sectionEight (s : ℝ) (hs : 0 < s) :
    let T := batches s hs + 1
    let Q := queries s hs n (allowance s hs)
    ∃ (ask : Seeds s hs → Rule (Cell n) ℚ) (row col : Seeds s hs → RowOutput n)
      (est : Seeds s hs → Transcript (Cell n) ℚ → ℝ),
      SearchGuarantee (law s hs) ask row col T s Q ∧ ValueGuarantee (law s hs) ask est T s Q := by
  obtain ⟨ask,row,col,est,works⟩ := performance (n := n) s hs
  let entry (A : MatrixInput n) (ha : legal A) := works A ha.1
  refine ⟨ask,row,col,est,⟨fun A ha => (entry A ha).1.mcost, fun A ha => (entry A ha).1.icost,
    fun A ha => (entry A ha).1.cost, fun A ha => (entry A ha).1.mwin, fun A ha => (entry A ha).1.win⟩,
    ⟨fun A ha => (entry A ha).2.mcost,fun A ha => (entry A ha).2.icost,fun A ha => (entry A ha).2.cost,?_,?_⟩⟩
  · intro A ha v cert
    rw [← certified_value cert]
    exact (entry A ha).2.mwin
  · intro A ha v cert
    rw [← certified_value cert]
    exact (entry A ha).2.win

/-- On *all* rational matrices in the unit cube, the fitted solver belongs
to both quantified private-coin families used for the dense lower bound. -/
theorem families (s : ℝ) (hs : 0 < s) :
    let μ := fun _ : ℕ => law s hs
    let T := batches s hs + 1
    let q := fun n : ℕ => (queries s hs n (allowance s hs) : ℝ)
    DenseLowerMatch.AllSearch μ T s q ∧ DenseLowerMatch.AllValue μ T s q := by
  constructor
  · intro n hn
    let _ : NeZero n := ⟨hn.ne'⟩
    obtain ⟨ask,row,col,_,works⟩ := performance (n := n) s hs
    exact ⟨ask,row,col, fun A hA => (works A hA).1⟩
  · intro n hn
    let _ : NeZero n := ⟨hn.ne'⟩
    obtain ⟨ask,_,_,est,works⟩ := performance (n := n) s hs
    exact ⟨ask,est,fun A hA => (works A hA).2⟩

/-- The lower bound applies directly to this concrete solver family. The
un-padded solver already meets the upper bound, and the normalization adds
exactly one batch without increasing the public worst-case query budget. -/
theorem direct_comparison (s : ℝ) (hs : 0 < s) (hsmall : s ≤ 1/64) :
    1/(4*Real.sqrt s) < ((batches s hs + 1 : ℕ):ℝ) := by
  obtain ⟨_,_,C,hC,hq⟩ := DenseMain.basic_dense_bounds s hs (by linarith)
  have hsub := DenseLowerMatch.basic_budget_subquadratic
    (fun n => (queries s hs n (allowance s hs):ℝ)) hC hq
  exact DenseLowerMatch.all_necessary s hs hsmall (fun _ => law s hs)
    (batches s hs+1) (fun n => (queries s hs n (allowance s hs):ℝ)) hsub
    (fun _ => Nat.cast_nonneg _) (Or.inl (families s hs).1)

#print axioms direct_comparison
#print axioms outcome_event
#print axioms performance
#print axioms sectionEight
end
end Paper01.Upper.DenseLowerAdapters



