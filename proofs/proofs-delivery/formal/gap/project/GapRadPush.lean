import GapRadBoost
import ColumnSampling

/-! Transfer sample-position weights to the label-domain ColumnCover used
by the threshold algorithm. Opponents can be selected after the pool is
known, and the cumulative pool can contain additional labels. -/
namespace Paper01.GapRad
open Finset Upper.DenseTransfer

theorem fits_to_label_cover {V I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (A : V → J → ℝ) (cap : J → ℝ) (δ : ℝ) (sample : K → J) (P : Set J)
    (hP : Set.range sample ⊆ P) (v : I → V) (fit : Fits A cap δ sample) :
    ColumnCover (fun i j => A (v i) j) P cap δ := by
  intro u hu _
  obtain ⟨w, hw, hm, hf⟩ := fit u hu
  obtain ⟨u', hu', hs, hm', he⟩ := ColumnSampling.coalesce sample w hw
  refine ⟨u', hu', fun j hj => hs j (fun h => hj (hP h)), hm'.trans hm, fun i => ?_⟩
  rw [abs_sub_comm]
  change |(∑ j, u j * A (v i) j) - ∑ j, u' j * A (v i) j| ≤ δ
  rw [he (A (v i))]
  exact hf (v i)

#print axioms fits_to_label_cover
end Paper01.GapRad
