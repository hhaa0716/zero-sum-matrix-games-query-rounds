import TrialTree
import DenseStateKernel

/-! Finite probability law for an entire threshold trial. Each feasible
node uses the reference distribution obtained from the *current* center,
then the two distributions of the LP bound by the columns actually read.
The initial survey is fixed in this module, and branch stopping and cap
events can be instantiated by a terminal predicate. -/

namespace Paper01.Upper.DenseStageLaw

open Finset DenseStage DensePrefix
open scoped Classical
noncomputable section

variable {n N k : ℕ} [NeZero n]

def kernel (A : Matrix n) (initial : Set (Fin n)) (v δ : ℝ) (L m : ℕ)
    (t : ℕ) (tape : Tape n N k) (a : Atom n N k) : ℝ :=
  DenseStateKernel.weight A (branchRows A initial tape v δ L t) tape v δ L m t a

theorem kernel_nonneg (A : Matrix n) (initial : Set (Fin n)) (v δ : ℝ) (L m t : ℕ)
    (tape : Tape n N k) (a : Atom n N k) : 0 ≤ kernel A initial v δ L m t tape a := by
  unfold kernel
  exact DenseStateKernel.weight_nonneg A (branchRows A initial tape v δ L t) tape v δ L m t a

theorem kernel_total (A : Matrix n) (initial : Set (Fin n)) (v δ : ℝ) (L m t : ℕ)
    (tape : Tape n N k) : ∑ a, kernel A initial v δ L m t tape a = 1 := by
  unfold kernel
  exact DenseStateKernel.weight_total A (branchRows A initial tape v δ L t) tape v δ L m t

def chance (A : Matrix n) (initial : Set (Fin n)) (v δ : ℝ) (L m T : ℕ)
    (event : Tape n N k → Prop) (base : Tape n N k) : ℝ :=
  TrialTree.probability (kernel A initial v δ L m) write event T 0 base

theorem chance_unit (A : Matrix n) (initial : Set (Fin n)) (v δ : ℝ) (L m T : ℕ)
    (event : Tape n N k → Prop) (base : Tape n N k) :
    chance A initial v δ L m T event base ∈ Set.Icc (0:ℝ) 1 :=
  TrialTree.in_unit (kernel A initial v δ L m) write (kernel_nonneg A initial v δ L m)
    (kernel_total A initial v δ L m) event T 0 base

theorem trial_transfer (A : Matrix n) (initial : Set (Fin n)) (v δ ξ : ℝ) (L m T : ℕ)
    (hξ : 0 ≤ ξ) (event : Tape n N k → Prop) (base : Tape n N k)
    (localLaw : ∀ j < T, ∀ (tape : Tape n N k),
      let B := branchRows A initial tape v δ L j
      (RestrictedSolve.feasible A B v).Nonempty →
      ∑ a ∈ univ.filter (fun a => ¬SampleGood A B (write j tape a) v δ L m j),
        DenseStateKernel.weight A B tape v δ L m j a ≤ 3*ξ)
    (terminal : ∀ tape, validPrefix A initial tape v δ L m T → ¬ event tape) :
    chance A initial v δ L m T event base ≤ (T:ℝ)*(3*ξ) := by
  unfold chance
  apply TrialTree.first_failure (kernel A initial v δ L m) write (kernel_nonneg A initial v δ L m)
    (kernel_total A initial v δ L m) (fun j tape => validPrefix A initial tape v δ L m j)
    event T (3*ξ) (by linarith) _ terminal base (validPrefix_zero A initial base v δ L m)
  intro j hj tape hprev
  let B := branchRows A initial tape v δ L j
  change (∑ a ∈ univ.filter (fun a => ¬validPrefix A initial (write j tape a) v δ L m (j+1)),
    DenseStateKernel.weight A B tape v δ L m j a) ≤ 3*ξ
  by_cases hB : (RestrictedSolve.feasible A B v).Nonempty
  · apply le_trans _ (localLaw j hj tape hB)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro a ha
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      intro good
      apply (mem_filter.mp ha).2
      exact validPrefix_write A initial tape v δ L m j a hprev (fun _ => good)
    · intro a _ _
      exact DenseStateKernel.weight_nonneg A B tape v δ L m j a
  · have hall (a : Atom n N k) : validPrefix A initial (write j tape a) v δ L m (j+1) :=
      validPrefix_write A initial tape v δ L m j a hprev (fun hw => False.elim (hB hw))
    have empty : univ.filter (fun a => ¬validPrefix A initial (write j tape a) v δ L m (j+1)) = ∅ := by
      ext a
      simp [hall a]
    rw [empty, sum_empty]
    linarith

/-- No unverified stage failure probability is an assumption: the finite
conditional laws use the explicit budget for each of the three draws.
Only the desired interpretation of a completely successful path is an input. -/
theorem trial_event (A : Matrix n) (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (initial : Set (Fin n)) (v δ ξ : ℝ) (L m T : ℕ) (hδ : 0 < δ) (hξ : 0 < ξ)
    (hN : N = Paper01.ColumnSampling.sampleSize n n ((2:ℝ)^m) δ ξ)
    (budget : Real.log (2*(n:ℝ)/ξ) ≤ 2*((k+1:ℕ):ℝ)*δ^2)
    (event : Tape n N k → Prop) (base : Tape n N k)
    (terminal : ∀ tape, validPrefix A initial tape v δ L m T → ¬ event tape) :
    chance A initial v δ L m T event base ≤ (T:ℝ)*(3*ξ) := by
  apply trial_transfer A initial v δ ξ L m T hξ.le event base _ terminal
  intro j _ tape B hne
  exact DenseStateKernel.failure_le A hA B tape v δ ξ L m j hδ hξ hne hN budget

theorem prefix_failure (A : Matrix n) (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (initial : Set (Fin n)) (v δ ξ : ℝ) (L m T : ℕ) (hδ : 0 < δ) (hξ : 0 < ξ)
    (hN : N = Paper01.ColumnSampling.sampleSize n n ((2:ℝ)^m) δ ξ)
    (budget : Real.log (2*(n:ℝ)/ξ) ≤ 2*((k+1:ℕ):ℝ)*δ^2) (base : Tape n N k) :
    chance A initial v δ L m T
      (fun tape => ¬ validPrefix A initial tape v δ L m T) base ≤ (T:ℝ)*(3*ξ) :=
  trial_event A hA initial v δ ξ L m T hδ hξ hN budget _ base (fun _ hg h => h hg)

/-- Same adaptive guarantee at the integer counts used by the end-to-end
query accounting rather than the standalone Lemma 1 sample-size witness. -/
theorem trial_event_draws (A : Matrix n) (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (initial : Set (Fin n)) (v δ ξ : ℝ) (L m T : ℕ) (hδ : 0 < δ) (hξ : 0 < ξ)
    (hξ1 : ξ < 1)
    (hN : N = Paper01.DrawCounts.columnDraws n (Paper01.DrawCounts.netSize n δ) ((2:ℝ)^m) δ ξ)
    (budget : Real.log (2*(n:ℝ)/ξ) ≤ 2*((k+1:ℕ):ℝ)*δ^2)
    (event : Tape n N k → Prop) (base : Tape n N k)
    (terminal : ∀ tape, validPrefix A initial tape v δ L m T → ¬ event tape) :
    chance A initial v δ L m T event base ≤ (T:ℝ)*(3*ξ) := by
  apply trial_transfer A initial v δ ξ L m T hξ.le event base _ terminal
  intro j _ tape B hne
  exact DenseStateKernel.failure_le_draws A hA B tape v δ ξ L m j hδ hξ hξ1 hne hN budget

#print axioms prefix_failure
end
end Paper01.Upper.DenseStageLaw
