import Mathlib.Analysis.Convex.KreinMilman

/-! A continuous linear objective on a nonempty compact set attains its maximum
at an extreme point. Applied to the value coordinate of a bounded game LP, this
allows the tight constraints defining that point to be selected independently
of the objective. -/
namespace Paper01.GapExtremeMax

theorem endpoint {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [T2Space E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] {S : Set E}
    (compact : IsCompact S) (nonempty : S.Nonempty) (l : E →L[ℝ] ℝ) :
    ∃ x ∈ S.extremePoints ℝ, ∀ y ∈ S, l y ≤ l x := by
  have face : IsExposed ℝ S {x ∈ S | ∀ y ∈ S, l y ≤ l x} := fun _ => ⟨l, rfl⟩
  obtain ⟨z, hz, maximal⟩ := compact.exists_isMaxOn nonempty l.continuous.continuousOn
  obtain ⟨x, hx⟩ := (face.isCompact compact).extremePoints_nonempty ⟨z, hz, maximal⟩
  exact ⟨x, face.isExtreme.extremePoints_subset_extremePoints hx, hx.1.2⟩

theorem coordinate {ι : Type*} {S : Set (ι → ℝ)}
    (compact : IsCompact S) (nonempty : S.Nonempty) (j : ι) :
    ∃ x ∈ S.extremePoints ℝ, ∀ y ∈ S, y j ≤ x j :=
  endpoint compact nonempty (ContinuousLinearMap.proj j)

#print axioms endpoint
#print axioms coordinate
end Paper01.GapExtremeMax
