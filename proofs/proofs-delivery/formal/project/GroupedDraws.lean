import ProductBad
import GroupedRowDraw

/-! The full single-batch group survey in §5. The cost and law below use
the same tuples, including deterministic whole-group reads for small groups. -/
namespace Paper01.Upper.GroupedDraws

open Finset Paper01.DrawCounts GroupedRowDraw
open scoped Classical

variable {n H N : ℕ}

abbrev Survey (G : Fin H → Finset (Fin n)) (N : ℕ) := ∀ t, Outcome (G t) N

noncomputable def law (G : Fin H → Finset (Fin n)) (w : Survey G N) : ℝ :=
  ∏ t, weight (G t) (w t)

def observed (G : Fin H → Finset (Fin n)) (w : Survey G N) : Finset (Fin n) :=
  univ.biUnion (fun t => readRows (G t) (w t))

def AllCover (A : Fin n → Fin n → ℝ) (G : Fin H → Finset (Fin n))
    (v δ η : ℝ) (w : Survey G N) : Prop :=
  ∀ t, Covers A (G t) (readRows (G t) (w t)) v δ η

theorem law_nonneg (G : Fin H → Finset (Fin n)) (w : Survey G N) : 0 ≤ law G w :=
  prod_nonneg fun t _ => weight_nonneg (G t) (w t)

theorem law_total (G : Fin H → Finset (Fin n)) (N : ℕ) : ∑ w : Survey G N, law G w = 1 := by
  unfold law
  rw [← Fintype.prod_sum]
  calc
    _ = ∏ _ : Fin H, (1:ℝ) := prod_congr rfl (fun t _ => weight_total (G t) N)
    _ = _ := by simp

theorem observed_card (G : Fin H → Finset (Fin n)) (w : Survey G N) :
    (observed G w).card ≤ H*N := by
  simpa [observed] using card_biUnion_le_card_mul univ (fun t => readRows (G t) (w t)) N
    (fun t _ => readRows_card (G t) (w t))

/-- A strategy chosen after the entire survey and the LP is subject
to the row-fraction bound simultaneously in every group. -/
theorem survey_failure [NeZero n]
    (A : Fin n → Fin n → ℝ) (hA : ∀ i j, A i j ∈ Set.Icc 0 1)
    (G : Fin H → Finset (Fin n)) (v : ℝ) {δ η ξ : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hξ : 0 < ξ) (hN : N = rowDraws n (netSize n δ) η ξ) :
    ∑ w ∈ univ.filter (fun w : Survey G N => ¬ AllCover A G v δ η w),
       law G w ≤ H*ξ := by
  classical
  have u := Paper01.ProductBad.union_bound (T := Fin H) (X := fun t => Outcome (G t) N)
    (fun t o => weight (G t) o) (fun t o => weight_nonneg (G t) o) (fun t => weight_total (G t) N)
    (fun t o => Covers A (G t) (readRows (G t) o) v δ η) ξ
    (fun t => group_failure A hA (G t) v hδ hη hξ hN)
  rw [Fintype.card_fin] at u
  convert u using 1
  apply sum_congr
  · ext w
    simp only [mem_filter, mem_univ, true_and]
    rfl
  · intro w _
    rfl

#print axioms survey_failure
#print axioms observed_card
end Paper01.Upper.GroupedDraws
