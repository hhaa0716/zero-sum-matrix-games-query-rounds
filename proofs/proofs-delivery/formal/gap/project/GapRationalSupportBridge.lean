import GapRationalSupport
namespace Paper01.GapRationalSupport
open Upper.IntervalSolver Finset GapRationalSparseGeometry
open scoped Classical
noncomputable section

private def push {I K : Type*} [Fintype I] [Fintype K] (lab : K → I) (x : Mix K) : Mix I :=
  ⟨fun i => ∑ k, if lab k = i then x.val k else 0,
    fun _ => sum_nonneg fun k _ => by split <;> simp [x.property.1],
    by rw [sum_comm]; simpa using x.property.2⟩

private theorem push_mean {I K : Type*} [Fintype I] [Fintype K]
    (lab : K → I) (x : Mix K) (f : I → ℝ) :
    mean (push lab x) f = mean x (fun k => f (lab k)) := by
  unfold mean push
  dsimp only
  simp_rw [sum_mul]
  rw [sum_comm]
  simp [ite_mul]

private theorem push_card {I K : Type*} [Fintype I] [Fintype K]
    (lab : K → I) (x : Mix K) :
    (univ.filter (fun i => (push lab x).val i ≠ 0)).card ≤ Fintype.card K := by
  apply (card_le_card (t := univ.image lab) ?_).trans
    (card_image_le.trans_eq card_univ)
  intro i hi
  by_contra hn
  have hnone (k : K) : lab k ≠ i := fun he =>
    hn (mem_image.mpr ⟨k, mem_univ _, he⟩)
  exact (mem_filter.mp hi).2 (by simp [push, hnone])

/-- Ordinary support-cardinality formulation of one-sided near-optimal play. -/
def HasSparseStrategy {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (A : I → J → ℝ) (w : ℕ) (η : ℝ) : Prop :=
  (∃ x : Mix I, (univ.filter (fun i => x.val i ≠ 0)).card ≤ w ∧
    ∀ j, gameValue A - η ≤ mean x (fun i => A i j)) ∨
  (∃ y : Mix J, (univ.filter (fun j => y.val j ≠ 0)).card ≤ w ∧
    ∀ i, mean y (fun j => A i j) ≤ gameValue A + η)

theorem of_labels {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] {w : ℕ} {η : ℝ} {A : I → J → ℝ}
    (h : SparseSide A w η) : HasSparseStrategy A w η := by
  rcases h with ⟨lab, x, good⟩ | ⟨lab, y, good⟩
  · refine Or.inl ⟨push lab x, by simpa using push_card lab x, fun j => ?_⟩
    rw [push_mean]
    exact good j
  · refine Or.inr ⟨push lab y, by simpa using push_card lab y, fun i => ?_⟩
    rw [push_mean]
    exact good i

#print axioms of_labels
end
end Paper01.GapRationalSupport

namespace Paper01.GapRationalSupport
open Upper.IntervalSolver GapRationalSparseGeometry

/-- The lookup-table promise exactly describes the usual one-sided sparse
strategy condition, including an arbitrary additive slack in optimality. -/
theorem sparseSide_iff {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] {w : ℕ} [NeZero w] {η : ℝ} {A : I → J → ℝ} :
    SparseSide A w η ↔ HasSparseStrategy A w η := by
  refine ⟨of_labels, ?_⟩
  rintro (⟨x, card, good⟩ | ⟨y, card, good⟩)
  · obtain ⟨lab, z, h⟩ := enumerate x card
    refine Or.inl ⟨lab, z, fun j => ?_⟩
    rw [← h (fun i => A i j)]
    exact good j
  · obtain ⟨lab, z, h⟩ := enumerate y card
    refine Or.inr ⟨lab, z, fun i => ?_⟩
    rw [← h (fun j => A i j)]
    exact good i

#print axioms sparseSide_iff
end Paper01.GapRationalSupport
