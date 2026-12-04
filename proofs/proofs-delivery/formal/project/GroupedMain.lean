import GroupedStageLaw
import GroupedOuter

/-! The actual §5 finite probability tree with every quota instantiated.
At each stage, the sampled row groups and the within-round distributions
come from the corresponding prefix; the threshold is the current midpoint. -/
namespace Paper01.Upper.GroupedMain
open Finset DenseStage DenseStageAnswer GroupedParameters StageBudget
open scoped Classical
noncomputable section
variable {n : ℕ} [NeZero n]

abbrev Choices (n : ℕ) (a ξ : ℝ) (j : ℕ) := GroupedStageLaw.Choices n
  (steps a (tolerance j)) (H a) (columns n a (tolerance j) ξ) (k n a (tolerance j) ξ)

/-- Unused slots of the tape are initialized independently of the matrix. -/
def base (n N k : ℕ) [NeZero n] : GroupedPrefix.State n N k :=
  ⟨⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩,fun _ _ => ∅⟩

def law (A : Matrix n) (a ξ : ℝ) (j : ℕ) (v : ℝ) (w : Choices n a ξ j) : ℝ :=
  let e := tolerance j
  GroupedStageLaw.pathMass A v (delta a e) (η n a e) (potentialDepth n) (clippingExponent n a)
    (steps a e) (H a) (survey n a e ξ) (base n _ _) w

def reply (A : Matrix n) (a ξ : ℝ) (j : ℕ) (v : ℝ) (w : Choices n a ξ j) :
    Option (DenseStageAnswer.Reply n) :=
  let e := tolerance j
  GroupedStageLaw.pathReply A v e a (steps a e) (H a) (survey n a e ξ) (base n _ _) w

theorem law_nonneg (A : Matrix n) (a ξ : ℝ) (j : ℕ) (v : ℝ) (w : Choices n a ξ j) :
    0 ≤ law A a ξ j v w :=
  GroupedStageLaw.nonneg A v (delta a (tolerance j)) (η n a (tolerance j)) (potentialDepth n)
    (clippingExponent n a) (steps a (tolerance j)) (H a) (survey n a (tolerance j) ξ) (base n _ _) w

theorem law_total (A : Matrix n) (a ξ : ℝ) (j : ℕ) (v : ℝ) :
    ∑ w, law A a ξ j v w = 1 :=
  GroupedStageLaw.total A v (delta a (tolerance j)) (η n a (tolerance j)) (potentialDepth n)
    (clippingExponent n a) (steps a (tolerance j)) (H a) (survey n a (tolerance j) ξ) (base n _ _)

theorem stage_failure (hn : 1<n) (A : Matrix n) (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (a ξ : ℝ) (ha : 0<a) (hξ : 0<ξ) (hξ1 : ξ<1) (j : ℕ) (v : ℝ) :
    ∑ w ∈ univ.filter (fun w => ¬Sound A v (tolerance j) (reply A a ξ j v w)), law A a ξ j v w ≤
      (steps a (tolerance j):ℝ) * ((H a:ℝ)+3)*ξ := by
  let e := tolerance j
  have he : 0 < e := div_pos (width_pos j) (by norm_num)
  have h := GroupedStageLaw.path_bad_mass hn A hA v e a ξ he ha hξ hξ1
    (steps a e) (H a) (survey n a e ξ) rfl rfl (base n (columns n a e ξ) (k n a e ξ))
    rfl rfl (empirical_entropy he hξ hξ1)
  rw [mul_assoc]
  apply le_trans _ h
  apply le_of_eq
  apply sum_congr
  · apply Finset.ext
    intro w
    constructor
    · intro hw
      exact mem_filter.mpr ⟨mem_univ w, (mem_filter.mp hw).2⟩
    · intro hw
      exact mem_filter.mpr ⟨mem_univ w, (mem_filter.mp hw).2⟩
  · intro _ _
    rfl

def initial (n : ℕ) [NeZero n] : IntervalSolver.Mix (Fin n) :=
  ⟨Pi.single (0 : Fin n) 1, single_mem_stdSimplex ℝ _⟩

def risk (A : Matrix n) (a s : ℝ) (hs : 0<s) : ℝ :=
  GroupedOuter.failure A s hs (law A a (allowance a s)) (reply A a (allowance a s))
    (initial n) (initial n)

/-- Both objectives are tested on the final strategies and midpoint of the
same adaptive computation. The risk bound is uniform over input matrices. -/
theorem failure_le (hn : 1<n) (A : Matrix n) (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (a s : ℝ) (ha : 0<a) (hs : 0<s) (hs1 : s<1) : risk A a s hs ≤ 1/6 := by
  obtain ⟨hξ,hξ1⟩ := allowance_range a hs hs1
  exact GroupedOuter.failure_bound A hA a s ha hs hs1 _ _
    (law_nonneg A a _) (law_total A a _)
    (fun j _ v => stage_failure hn A hA a _ ha hξ hξ1 j v) (initial n) (initial n)

#print axioms stage_failure
#print axioms failure_le
end
end Paper01.Upper.GroupedMain
