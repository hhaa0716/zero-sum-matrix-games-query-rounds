import DegreeOne

/-! The actual second batch in §9: choose the top and bottom M baselines,
read the *strictly* high rows and *strictly* low columns, and fill every
other deviation with zero. The filled problem has the same retained core. -/

namespace Paper01.Upper.DegreeOne

open Finset

variable {I J 𝕜 : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- An order statistic with ties: M rows meet the cutoff, and every row
strictly above the cutoff belongs to the selected M. -/
theorem top_selection (b : I → 𝕜) (M : ℕ) (hM : 0 < M) (hcard : M ≤ Fintype.card I) :
    ∃ (S : Finset I) (t : 𝕜), S.card = M ∧ (∀ i ∈ S, t ≤ b i) ∧ (∀ i, t < b i → i ∈ S) := by
  classical
  let choices := (univ : Finset I).powersetCard M
  have hne : choices.Nonempty := powersetCard_nonempty.2 (by simpa using hcard)
  obtain ⟨S, hS, hmax⟩ := exists_max_image choices (fun X : Finset I => ∑ i ∈ X, b i) hne
  have hSM : S.card = M := (mem_powersetCard.mp hS).2
  have hSne : S.Nonempty := card_pos.mp (hSM ▸ hM)
  obtain ⟨z, hz, hmin⟩ := exists_min_image S b hSne
  refine ⟨S, b z, hSM, hmin, ?_⟩
  intro i hi
  by_contra hn
  have hnot : i ∉ S.erase z := fun h => hn (mem_of_mem_erase h)
  have hc : (insert i (S.erase z)).card = M := by
    rw [card_insert_of_notMem hnot, card_erase_of_mem hz, hSM]; omega
  have hcomp := hmax (insert i (S.erase z)) (mem_powersetCard.mpr ⟨subset_univ _, hc⟩)
  rw [sum_insert hnot] at hcomp
  linarith [sum_erase_add _ b hz]

theorem bottom_selection (c : J → 𝕜) (M : ℕ) (hM : 0 < M) (hcard : M ≤ Fintype.card J) :
    ∃ (S : Finset J) (q : 𝕜), S.card = M ∧ (∀ j ∈ S, c j ≤ q) ∧ (∀ j, c j < q → j ∈ S) := by
  obtain ⟨S, a, hc, hlo, hhi⟩ := top_selection (fun j => -c j) M hM hcard
  exact ⟨S, -a, hc, fun j hj => by linarith [hlo j hj], fun j hj => hhi j (by linarith)⟩

def secondBatch (b : I → 𝕜) (c : J → 𝕜) (t q : 𝕜) : Finset (I × J) :=
  (univ.filter (fun i => t < b i) ×ˢ univ) ∪ (univ ×ˢ univ.filter (fun j => c j < q))

omit [Field 𝕜] [IsStrictOrderedRing 𝕜] in
theorem secondBatch_cost (b : I → 𝕜) (c : J → 𝕜) (t q : 𝕜)
    (S : Finset I) (D : Finset J) (hi : ∀ i, t < b i → i ∈ S) (lo : ∀ j, c j < q → j ∈ D) :
    (secondBatch b c t q).card ≤ S.card * Fintype.card J + Fintype.card I * D.card := by
  have hR : (univ.filter (fun i => t < b i)).card ≤ S.card :=
    card_le_card (fun i h => hi i (mem_filter.mp h).2)
  have hC : (univ.filter (fun j => c j < q)).card ≤ D.card :=
    card_le_card (fun j h => lo j (mem_filter.mp h).2)
  unfold secondBatch
  apply (card_union_le _ _).trans
  simp only [card_product, card_univ]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hR) (Nat.mul_le_mul_left _ hC)

omit [Field 𝕜] [IsStrictOrderedRing 𝕜] in
/-- With n×n action sets the first and second batches together read at most
(8+2M)n cells. Repeated reads between batches need not be cached for this bound. -/
theorem batch_cost {n M : ℕ} (b c : Fin n → 𝕜) (t q : 𝕜)
    (S D : Finset (Fin n)) (hS : S.card = M) (hD : D.card = M)
    (hi : ∀ i, t < b i → i ∈ S) (lo : ∀ j, c j < q → j ∈ D)
    (first : Finset (Fin n × Fin n)) (hf : first.card ≤ 8*n) :
    first.card + (secondBatch b c t q).card ≤ (8+2*M)*n := by
  have h := secondBatch_cost b c t q S D hi lo
  simp only [Fintype.card_fin, hS, hD] at h
  calc
    _ ≤ 8*n + (M*n + n*M) := Nat.add_le_add hf h
    _ = _ := by ring

/-- Only read cells selected by the second batch. This is an explicit
finite-oracle computation; no unseen entry is used in the else branch. -/
def observed (b : I → 𝕜) (c : J → 𝕜) (t q : 𝕜) (A : I → J → 𝕜) (i : I) (j : J) : 𝕜 :=
  if t < b i ∨ c j < q then A i j - (b i + c j) else 0

omit [IsStrictOrderedRing 𝕜] in
theorem observed_ext (b : I → 𝕜) (c : J → 𝕜) (t q : 𝕜) (A B : I → J → 𝕜)
    (reads : ∀ i j, (i,j) ∈ secondBatch b c t q → A i j = B i j) :
    observed b c t q A = observed b c t q B := by
  classical
  funext i j
  unfold observed
  split_ifs with h
  · rw [reads i j (by simpa [secondBatch] using h)]
  · rfl

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [IsStrictOrderedRing 𝕜] in
private theorem observed_nonzero (b : I → 𝕜) (c : J → 𝕜) (t q : 𝕜)
    (E A : I → J → 𝕜) (hA : ∀ i j, A i j = b i + c j + E i j) {i j}
    (hn : observed b c t q A i j ≠ 0) : E i j ≠ 0 := by
  intro h
  simp [observed, hA, h] at hn

omit [DecidableEq I] [DecidableEq J] [IsStrictOrderedRing 𝕜] in
theorem observed_sparse (b : I → 𝕜) (c : J → 𝕜) (t q : 𝕜)
    (E A : I → J → 𝕜) (hA : ∀ i j, A i j = b i + c j + E i j)
    (rs : SparseRows E) (cs : SparseCols E) :
    SparseRows (observed b c t q A) ∧ SparseCols (observed b c t q A) := by
  constructor <;> intro l
  · refine le_trans (card_le_card ?_) (rs l)
    intro j h; exact mem_filter.mpr ⟨mem_univ _, observed_nonzero _ _ _ _ _ _ hA (mem_filter.mp h).2⟩
  · refine le_trans (card_le_card ?_) (cs l)
    intro i h; exact mem_filter.mpr ⟨mem_univ _, observed_nonzero _ _ _ _ _ _ hA (mem_filter.mp h).2⟩

omit [DecidableEq I] [DecidableEq J] [IsStrictOrderedRing 𝕜] in
theorem observed_core (b : I → 𝕜) (c : J → 𝕜) (t q : 𝕜)
    (E A : I → J → 𝕜) (hA : ∀ i j, A i j = b i + c j + E i j)
    (rs : SparseRows E) (cs : SparseCols E) :
    let H := fun i => t < b i
    let L := fun j => c j < q
    let F := observed b c t q A
    (∀ i, KeepRow H L E i ↔ KeepRow H L F i) ∧
    (∀ j, KeepCol H L E j ↔ KeepCol H L F j) ∧
    (∀ i j, KeepRow H L E i ∨ KeepCol H L E j → E i j = F i j) := by
  dsimp only
  let H := fun i => t < b i
  let L := fun j => c j < q
  let F := observed b c t q A
  have ho : ∀ i j, H i ∨ L j → E i j = F i j := by
    intro i j h
    change t < b i ∨ c j < q at h
    unfold F observed; rw [if_pos h, hA]; ring
  have ⟨hr,hc⟩ := retention_from_observations H L E F ho
  have ⟨sF_r, sF_c⟩ := observed_sparse b c t q E A hA rs cs
  refine ⟨hr,hc, ?_⟩
  intro i j hij
  rcases hij with hi | hj
  · exact determined H L E F rs sF_r ho hi j
  · exact determined L H (fun j i => E i j) (fun j i => F i j) cs sF_c
      (fun j i h => ho i j h.symm) hj i

#print axioms top_selection
#print axioms batch_cost
#print axioms observed_core

end Paper01.Upper.DegreeOne
