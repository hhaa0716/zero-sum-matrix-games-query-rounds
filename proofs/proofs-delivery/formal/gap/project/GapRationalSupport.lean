import GapRationalSparseGeometry

/-! An ordinary support-cardinality promise admits a fixed-length weighted listing
that preserves the expectation of every real payoff. -/
namespace Paper01.GapRationalSupport
open Upper.IntervalSolver Finset
open scoped Classical

theorem enumerate {I : Type*} [Fintype I] [Nonempty I] {w : ℕ} [NeZero w]
    (x : Mix I) (hcard : (univ.filter (fun i => x.val i ≠ 0)).card ≤ w) :
    ∃ (lab : Fin w → I) (y : Mix (Fin w)),
      ∀ f : I → ℝ, mean x f = mean y (fun k => f (lab k)) := by
  classical
  let s := univ.filter (fun i => x.val i ≠ 0)
  obtain ⟨e⟩ : Nonempty (s ↪ Fin w) := Function.Embedding.nonempty_iff_card_le.mpr
    (by simpa only [Fintype.card_coe, Fintype.card_fin] using hcard)
  let lab := Function.extend (⇑e) (fun i : s => (i : I)) (fun _ => Classical.arbitrary I)
  have hlabel (i : s) : lab (e i) = (i : I) := e.injective.extend_apply _ _ _
  let wt (k : Fin w) := ∑ i : s, if e i = k then x.val i else 0
  have transfer (f : I → ℝ) :
      (∑ k, wt k * f (lab k)) = ∑ i, x.val i * f i := by
    calc
      _ = ∑ i : s, ∑ k, (if e i = k then x.val i else 0) * f (lab k) := by
        simp only [wt, Finset.sum_mul]
        rw [Finset.sum_comm]
      _ = ∑ i : s, x.val i * f i := by
        apply Finset.sum_congr rfl
        intro i _
        simp [ite_mul, hlabel]
      _ = ∑ i ∈ s, x.val i * f i := s.sum_coe_sort (fun i : I => x.val i * f i)
      _ = ∑ i, x.val i * f i := by
        apply Finset.sum_subset (Finset.subset_univ s)
        intro i _ hi
        have hz : x.val i = 0 := by simpa [s] using hi
        rw [hz, zero_mul]
  have positive (k : Fin w) : 0 ≤ wt k := Finset.sum_nonneg (fun i _ => by
    split_ifs
    · exact x.property.1 i
    · exact le_rfl)
  have normalized : ∑ k, wt k = 1 := by
    simpa [x.property.2] using transfer (fun _ => 1)
  exact ⟨lab, ⟨wt, positive, normalized⟩, fun f => (transfer f).symm⟩

#print axioms enumerate
end Paper01.GapRationalSupport
