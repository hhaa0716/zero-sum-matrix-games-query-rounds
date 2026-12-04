import FrontSurvivor
import GameAlternative

/-! Feasible local strategies form a nonempty compact convex polytope.
The two extra halfspaces only measure mass outside known sample sets. -/
namespace Paper01.FrontLocalSets

open Finset FrontCover FrontSurvivor
open scoped Classical
noncomputable section
variable {K : Type*} [Fintype K]

private def massMap (S : Set K) : (K → ℝ) →ₗ[ℝ] ℝ :=
  ∑ j ∈ univ.filter (fun j => j ∉ S), LinearMap.proj j

private theorem massMap_apply (S : Set K) (x : K → ℝ) :
    massMap S x = outside x S := by
  simp [massMap, outside, LinearMap.sum_apply]

private theorem local_eq (S L : Set K) (bs bl : ℝ) :
    {x | Local S L bs bl x} = stdSimplex ℝ K ∩
      ({x | massMap S x ≤ bs} ∩ {x | massMap (S ∪ L) x ≤ bl}) := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, massMap_apply]
  rfl

theorem convex_local (S L : Set K) (bs bl : ℝ) : Convex ℝ {x | Local S L bs bl x} := by
  rw [local_eq]
  apply (convex_stdSimplex ℝ K).inter
  exact (convex_halfSpace_le (massMap S).isLinear bs).inter
    (convex_halfSpace_le (massMap (S ∪ L)).isLinear bl)

theorem compact_local (S L : Set K) (bs bl : ℝ) : IsCompact {x | Local S L bs bl x} := by
  rw [local_eq]
  apply (isCompact_stdSimplex ℝ K).inter_right
  exact (isClosed_le (massMap S).continuous_on_pi continuous_const).inter
    (isClosed_le (massMap (S ∪ L)).continuous_on_pi continuous_const)

theorem nonempty_local (S L : Set K) (bs bl : ℝ) (hs : S.Nonempty)
    (hbs : 0 ≤ bs) (hbl : 0 ≤ bl) : {x | Local S L bs bl x}.Nonempty := by
  classical
  obtain ⟨j,hj⟩ := hs
  have zero (U : Set K) (hu : j ∈ U) : outside (Pi.single j 1) U = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have ne : i ≠ j := fun e => (mem_filter.mp hi).2 (e ▸ hu)
    simp [ne]
  exact ⟨Pi.single j 1, single_mem_stdSimplex ℝ j, (zero S hj).le.trans hbs,
    (zero (S ∪ L) (Or.inl hj)).le.trans hbl⟩

end
end Paper01.FrontLocalSets
