import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! Deterministic leave-two-out counting for duplicate-labelled training
slots. Stability only has to be available for deletions with a nonempty
remaining training set. -/
namespace Paper01.SingleLog.PairCover
open Finset
open scoped BigOperators
variable {I X : Type*} [DecidableEq I] [DecidableEq X]

private def oriented (P : Finset I) (after : I → Finset I) : Finset (I × I) :=
  P.biUnion fun i => (after i).image (Prod.mk i)

private theorem card_oriented (P : Finset I) (after : I → Finset I) {d : ℕ}
    (hp : P.card ≤ d) (ha : ∀ i ∈ P, (after i).card ≤ d) :
    (oriented P after).card ≤ d*d := by
  calc
    _ ≤ ∑ i ∈ P, ((after i).image (Prod.mk i)).card := card_biUnion_le
    _ ≤ ∑ _i ∈ P, d := sum_le_sum fun i hi => card_image_le.trans (ha i hi)
    _ = P.card*d := by simp
    _ ≤ d*d := Nat.mul_le_mul_right _ hp

theorem ordered_cover (bad : Finset (I × I)) (P : Finset I) (after : I → Finset I) {d : ℕ}
    (hp : P.card ≤ d) (ha : ∀ i ∈ P, (after i).card ≤ d)
    (cover : ∀ i j, (i,j) ∈ bad → (i ∈ P ∧ j ∈ after i) ∨ (j ∈ P ∧ i ∈ after j)) :
    bad.card ≤ 2*d^2 := by
  classical
  let pairs := oriented P after
  have edge (i j : I) (hi : i ∈ P) (hj : j ∈ after i) : (i,j) ∈ pairs :=
    mem_biUnion.mpr ⟨i,hi,mem_image.mpr ⟨j,hj,rfl⟩⟩
  have incl : bad ⊆ pairs ∪ pairs.image Prod.swap := by
    rintro ⟨i,j⟩ hm
    rcases cover i j hm with ⟨pi,pj⟩ | ⟨pj,pi⟩
    · exact mem_union_left _ (edge i j pi pj)
    · exact mem_union_right _ (mem_image.mpr ⟨(j,i),edge j i pj pi,rfl⟩)
  have hc := card_oriented P after hp ha
  calc
    _ ≤ (pairs ∪ pairs.image Prod.swap).card := card_le_card incl
    _ ≤ pairs.card + (pairs.image Prod.swap).card := card_union_le _ _
    _ ≤ pairs.card + pairs.card := Nat.add_le_add_left card_image_le _
    _ ≤ d*d + d*d := Nat.add_le_add hc hc
    _ = _ := by ring

/-- Slots i and j are ordered distinct training positions, with arbitrary
possibly coinciding labels. The only learner assumptions are a certificate
of size d, invariance under deleting unprotected slots, and exclusion of
training labels from the violation set. -/
theorem stable_double_violations (S : Finset I) (label : I → X)
    (viol : Finset I → Finset X) (protect : Finset I → Finset I) {d : ℕ}
    (size : ∀ U ⊆ S, (protect U).card ≤ d)
    (in_train : ∀ U ⊆ S, protect U ⊆ U)
    (exclude : ∀ U ⊆ S, ∀ i ∈ U, label i ∉ viol U)
    (stable : ∀ U ⊆ S, ∀ V ⊆ U, V.Nonempty → protect U ⊆ V → viol V = viol U)
    (hrest : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ((S.erase i).erase j).Nonempty) :
    ((S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧
      label p.1 ∈ viol ((S.erase p.1).erase p.2) ∧
      label p.2 ∈ viol ((S.erase p.1).erase p.2))).card ≤ 2*d^2 := by
  classical
  apply ordered_cover _ (protect S) (fun i => protect (S.erase i))
    (size S (Subset.rfl)) (fun i _ => size _ (erase_subset _ _))
  intro i j hbad
  obtain ⟨hmem,ne,hvi,hvj⟩ := mem_filter.mp hbad
  obtain ⟨hi,hj⟩ := mem_product.mp hmem
  have nonempty := hrest i hi j hj ne
  have subfull : (S.erase i).erase j ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have first : i ∈ protect S ∨ j ∈ protect S := by
    by_contra! missing
    have keep : protect S ⊆ (S.erase i).erase j := by
      intro a ha
      exact mem_erase.mpr ⟨fun eq => missing.2 (eq ▸ ha),mem_erase.mpr
        ⟨fun eq => missing.1 (eq ▸ ha),in_train S Subset.rfl ha⟩⟩
    rw [stable S Subset.rfl _ subfull nonempty keep] at hvi
    exact exclude S Subset.rfl i hi hvi
  have second (a b : I) (hb : b ∈ S) (hba : b ≠ a)
      (hv : label b ∈ viol ((S.erase a).erase b)) (hn : ((S.erase a).erase b).Nonempty) :
      b ∈ protect (S.erase a) := by
    by_contra missing
    have keep : protect (S.erase a) ⊆ (S.erase a).erase b := by
      intro k hk
      exact mem_erase.mpr ⟨fun eq => missing (eq ▸ hk),in_train _ (erase_subset _ _) hk⟩
    rw [stable _ (erase_subset _ _) _ (erase_subset _ _) hn keep] at hv
    exact exclude _ (erase_subset _ _) b (mem_erase.mpr ⟨hba,hb⟩) hv
  rcases first with hp | hp
  · exact Or.inl ⟨hp, second i j hj ne.symm hvj nonempty⟩
  · refine Or.inr ⟨hp, second j i hi ne ?_ ?_⟩
    · rw [erase_right_comm (a := j) (b := i)]
      exact hvi
    · rw [erase_right_comm (a := j) (b := i)]
      exact nonempty

#print axioms stable_double_violations
end Paper01.SingleLog.PairCover
