import RankCheck.PivotAlgorithm
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

namespace RankCheck.PivotAlgorithm
open Finset Set Matrix

/-- Compress the weights of a finite vector average by applying Carathéodory
in the actual span. Repeated vector labels are pushed back onto real actions. -/
theorem compress {I E : Type} [Fintype I] [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (v : I → E) (p : stdSimplex ℝ I) :
    ∃ q : stdSimplex ℝ I,
      (univ.filter fun i => q.val i ≠ 0).card ≤ Module.finrank ℝ E + 1 ∧
      ∑ i, q.val i • v i = ∑ i, p.val i • v i := by
  classical
  have hmem : (∑ i, p.val i • v i) ∈ convexHull ℝ (range v) :=
    (convex_convexHull ℝ _).sum_mem (fun i _ => p.property.1 i) p.property.2
      (fun i _ => subset_convexHull ℝ _ (mem_range_self i))
  obtain ⟨K, finite, z, wt, hz, independent, positive, total, average⟩ :=
    eq_pos_convex_span_of_mem_convexHull hmem
  let _ : Fintype K := finite
  have labels (k : K) : ∃ i, v i = z k := hz (mem_range_self k)
  let label (k : K) := Classical.choose (labels k)
  have hl (k : K) : v (label k) = z k := Classical.choose_spec (labels k)
  let q : stdSimplex ℝ I := ⟨fun i => ∑ k, if label k = i then wt k else 0,
    fun i => sum_nonneg (fun k _ => by split <;> simp [le_of_lt (positive k)]),
    by rw [sum_comm]; simpa using total⟩
  refine ⟨q, ?_, ?_⟩
  · calc
      _ ≤ (Finset.univ.image label).card := by
        apply Finset.card_le_card
        intro i hi
        by_contra hn
        have hnone (k : K) : label k ≠ i :=
          fun h => hn (mem_image.mpr ⟨k, mem_univ k, h⟩)
        exact (mem_filter.mp hi).2 (by simp [q, hnone])
      _ ≤ Fintype.card K := card_image_le.trans_eq card_univ
      _ ≤ _ := independent.card_le_finrank_succ.trans
        (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  · calc
      _ = ∑ k, wt k • v (label k) := by
        dsimp [q]
        simp_rw [Finset.sum_smul]
        rw [sum_comm]
        simp [ite_smul]
      _ = _ := by simpa only [hl] using average

variable {U V : Type} [Fintype U] [Fintype V]

theorem compress_rows (A : Matrix U V ℝ) (p : stdSimplex ℝ U) :
    ∃ q : stdSimplex ℝ U,
      (univ.filter fun i => q.val i ≠ 0).card ≤ A.rank + 1 ∧
      ∀ j, ∑ i, q.val i * A i j = ∑ i, p.val i * A i j := by
  let S := Submodule.span ℝ (range A.row)
  let v (i : U) : S := ⟨A i, Submodule.subset_span (mem_range_self i)⟩
  obtain ⟨q, hq, he⟩ := compress v p
  refine ⟨q, ?_, ?_⟩
  · simpa only [A.rank_eq_finrank_span_row] using hq
  · intro j
    have h := congrArg (fun s : S => (s : V → ℝ) j) he
    simpa [v, Submodule.coe_sum, Finset.sum_apply] using h

theorem exists_sparse_certificate [Nonempty U] [Nonempty V] (A : Matrix U V ℝ) :
    ∃ o : Output U V, Correct A o ∧
      (univ.filter fun i => o.row.val i ≠ 0).card ≤ A.rank + 1 ∧
      (univ.filter fun j => o.col.val j ≠ 0).card ≤ A.rank + 1 := by
  obtain ⟨p, hp, q, hq, z, hu, hl⟩ := RankCheck.Minimax.exists_certificate A
  obtain ⟨p', hps, hpe⟩ := compress_rows A ⟨p,hp⟩
  obtain ⟨q', hqs, hqe⟩ := compress_rows A.transpose ⟨q,hq⟩
  refine ⟨⟨p', q', z⟩, ⟨?_, ?_⟩, hps, ?_⟩
  · intro i
    calc
      _ = ∑ j, q'.val j * A.transpose j i := by simp [mul_comm, transpose_apply]
      _ = ∑ j, q j * A.transpose j i := hqe i
      _ ≤ z := by simpa [mul_comm, transpose_apply] using hu i
  · intro j
    exact (hl j).trans_eq (hpe j).symm
  · simpa using hqs

/-- A single public solver works for every interpolated matrix, regardless
of its payoff range. There are no hypotheses on existence or sparsity. -/
noncomputable def sparseSolver [Nonempty U] [Nonempty V] : Solver U V where
  solve A := Classical.choose (exists_sparse_certificate A)
  certificate A := (Classical.choose_spec (exists_sparse_certificate A)).1
  rowSize A := (Classical.choose_spec (exists_sparse_certificate A)).2.1
  colSize A := (Classical.choose_spec (exists_sparse_certificate A)).2.2

end RankCheck.PivotAlgorithm
