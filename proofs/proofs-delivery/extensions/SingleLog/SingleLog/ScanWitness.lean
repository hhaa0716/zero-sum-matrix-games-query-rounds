import SingleLog.CumulativeScan

/-! Protection of the initial slots needed for the cumulative thresholds
and the actually selected actions. Repeated labels use one representative. -/
namespace Paper01.SingleLog.ScanWitness
open Finset CumulativeScan
noncomputable section
variable {n T K : ℕ}

def extremum (seed : Finset (Fin n)) (hn : seed.Nonempty) [NeZero T]
    (score : Fin n → Fin T → ℚ) : Fin n × Fin T :=
  ((seed ×ˢ univ).exists_max_image (fun z => score z.1 z.2)
    (hn.product univ_nonempty)).choose

private theorem extremum_spec (seed : Finset (Fin n)) (hn : seed.Nonempty) [NeZero T]
    (score : Fin n → Fin T → ℚ) :
    (extremum seed hn score).1 ∈ seed ∧ ∀ i ∈ seed, ∀ q,
      score i q ≤ score (extremum seed hn score).1 (extremum seed hn score).2 := by
  have h := ((seed ×ˢ (univ : Finset (Fin T))).exists_max_image
    (fun z => score z.1 z.2) (hn.product univ_nonempty)).choose_spec
  exact ⟨(mem_product.mp h.1).1, fun i hi q => h.2 (i,q) (mem_product.mpr ⟨hi,mem_univ _⟩)⟩

theorem violations_after_deletion (large small : Finset (Fin n))
    (hn : large.Nonempty) [NeZero T] (score : Fin n → Fin T → ℚ)
    (sub : small ⊆ large) (keep : (extremum large hn score).1 ∈ small) :
    strictViol small score = strictViol large score := by
  ext i
  simp only [strictViol, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨q,h⟩
    exact ⟨q,fun j hj r => ((extremum_spec large hn score).2 j hj r).trans_lt
      (h _ keep (extremum large hn score).2)⟩
  · rintro ⟨q,h⟩
    exact ⟨q,fun j hj => h j (sub hj)⟩

variable {I : Type*} [DecidableEq I]

def representatives (slots : Finset I) (label : I → Fin n) (need : Finset (Fin n)) :
    Finset I := by
  classical
  let both := need ∩ slots.image label
  exact both.attach.image fun j => (mem_image.mp (mem_inter.mp j.property).2).choose

theorem representatives_spec (slots : Finset I) (label : I → Fin n) (need : Finset (Fin n)) :
    representatives slots label need ⊆ slots ∧
    (representatives slots label need).card ≤ need.card ∧
    ∀ j ∈ need, j ∈ slots.image label → j ∈ (representatives slots label need).image label := by
  classical
  let both := need ∩ slots.image label
  let witness (j : ↥both) := (mem_image.mp (mem_inter.mp j.property).2).choose
  have spec (j : ↥both) : witness j ∈ slots ∧ label (witness j) = j :=
    (mem_image.mp (mem_inter.mp j.property).2).choose_spec
  change both.attach.image witness ⊆ slots ∧
    (both.attach.image witness).card ≤ need.card ∧ _
  constructor
  · intro a ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    exact (spec j).1
  refine ⟨card_image_le.trans (by simpa using
    (card_le_card (inter_subset_left : both ⊆ need))),?_⟩
  intro j hj hs
  let z : ↥both := ⟨j,mem_inter.mpr ⟨hj,hs⟩⟩
  exact mem_image.mpr ⟨witness z,mem_image.mpr ⟨z,mem_attach _ _,rfl⟩,(spec z).2⟩

def needed (t : ℕ) (sample : Fin t → Fin K → Fin n) (witness : Fin t → Fin n) :=
  (univ : Finset (Fin t)).biUnion fun a => insert (witness a) (support (sample a))

theorem needed_card (t : ℕ) (sample : Fin t → Fin K → Fin n) (witness : Fin t → Fin n) :
    (needed t sample witness).card ≤ t*(K+1) := by
  calc
    _ ≤ ∑ a : Fin t, (insert (witness a) (support (sample a))).card := card_biUnion_le
    _ ≤ ∑ _a : Fin t, (K+1) := sum_le_sum fun a _ =>
      (card_insert_le ..).trans (Nat.add_le_add_right (support_card _) 1)
    _ = _ := by simp

theorem protect_run (t : ℕ) (slots : Finset I) (label : I → Fin n) (nonempty : slots.Nonempty)
    [NeZero T] (sample : Fin t → Fin K → Fin n) (score : Fin t → Fin n → Fin T → ℚ) :
    ∃ P ⊆ slots, P.card ≤ t*(K+1) ∧ ∀ keep, P ⊆ keep → keep ⊆ slots → ∀ a,
      (∀ z, sample a z ∈ slots.image label → sample a z ∈ keep.image label) ∧
      strictViol (keep.image label) (score a) = strictViol (slots.image label) (score a) := by
  classical
  let win (a : Fin t) := (extremum (slots.image label) (nonempty.image _) (score a)).1
  let need := needed t sample win
  obtain ⟨inside,size,found⟩ := representatives_spec slots label need
  refine ⟨representatives slots label need,inside,size.trans (needed_card t sample win),?_⟩
  intro keep sub large a
  have haveLabel (i) (hi : i ∈ need) (hs : i ∈ slots.image label) : i ∈ keep.image label :=
    image_subset_image sub (found i hi hs)
  constructor
  · intro z hs
    exact haveLabel _ (mem_biUnion.mpr ⟨a,mem_univ _, mem_insert_of_mem
      (mem_image.mpr ⟨z,mem_univ _,rfl⟩)⟩) hs
  · apply violations_after_deletion _ _ (nonempty.image _) _ (image_subset_image large)
    exact haveLabel (win a) (mem_biUnion.mpr ⟨a,mem_univ _,mem_insert_self ..⟩)
      (extremum_spec _ (nonempty.image _) (score a)).1

#print axioms protect_run
end
end Paper01.SingleLog.ScanWitness
