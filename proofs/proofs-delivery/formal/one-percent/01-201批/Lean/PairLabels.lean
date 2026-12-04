import PairBase
import NearSamplingRows

namespace Paper01.PairLabels
open PairBase Finset
open scoped Classical

theorem low_card {n k : ℕ} (v : Equiv.Perm (Fin n)) (h : k ≤ n) :
    (low v k).card = k := by
  have e : low v k = (NearSamplingRows.«prefix» n k).map v.toEmbedding := by
    ext i
    constructor
    · intro hi
      refine mem_map.mpr ⟨v.symm i,NearSamplingRows.mem_prefix _ |>.mpr ((mem_low ..).mp hi),?_⟩
      exact v.apply_symm_apply i
    · intro hi
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
      simpa using (NearSamplingRows.mem_prefix _).mp hj
  rw [e,card_map,NearSamplingRows.prefix_card h]

theorem low_subset {n a b : ℕ} (v : Equiv.Perm (Fin n)) (h : a≤b) :
    low v a ⊆ low v b := fun i hi => (mem_low v b i).mpr (((mem_low v a i).mp hi).trans_le h)

theorem zero_mem {n k : ℕ} [NeZero n] (v : Equiv.Perm (Fin n)) (hk : 0<k) :
    v 0 ∈ low v k := by simp [hk]

end Paper01.PairLabels
