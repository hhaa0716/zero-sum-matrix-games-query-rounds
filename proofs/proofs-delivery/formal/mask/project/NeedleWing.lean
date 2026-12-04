import NeedleTwo

/-! The first of two batches can use an exterior column, even if the
entire complement of the wing has already been made public. -/
namespace Paper01.NeedleWing
open NeedleTwo Adaptive
noncomputable section
open scoped Classical
variable {n : ℕ}

theorem two_exterior (R C : Finset (Fin n)) (a i j : Fin n) (b : ℝ)
    (S W : Board n) (ha : a ∈ C) (hi : i ∈ R) (hj : j ∈ C)
    (s : ∀ r ∈ R, ∀ c ∈ C, S (r,c) = 1 ↔ r = i)
    (noZero : ∀ c ∈ C, S (i,c) ≠ 0)
    (zero : ∀ r, W (r,j) = 0) :
    decode b (observe R C a S 2) = 1 ∧
    decode b (observe R C a W 2) = 1-b ∧
    ∀ A : Board n, queryCount (observe R C a A 2) = R.card+C.card := by
  have strong :=
    (two_batches R C a i S b hi (fun r hr => s r hr a ha)).1
  have empty : ¬ ∃ c ∈ C, S (i,c) = 0 := by
    rintro ⟨c,hc,h⟩
    exact noZero c hc h
  rw [if_neg empty] at strong
  have seen : ∃ z : Cell n, (z,(0:ℚ)) ∈ (observe R C a W 2).headD [] := by
    let r := picked a (observe R C a W 1)
    refine ⟨(r,j),?_⟩
    change ((r,j),(0:ℚ)) ∈ (outsideLine C r).map (fun q => (q,W q))
    apply List.mem_map.mpr
    refine ⟨(r,j),?_,?_⟩
    · exact List.mem_map.mpr ⟨j,Finset.mem_toList.mpr hj,rfl⟩
    · simp [zero]
  exact ⟨strong,by rw [decode,if_pos seen],reads R C a⟩

#print axioms two_exterior
end
end Paper01.NeedleWing
