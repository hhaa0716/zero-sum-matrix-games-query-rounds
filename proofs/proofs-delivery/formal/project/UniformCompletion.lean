import CollisionBound
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Permutations conditioned on an exposed prefix

`S` is the set of positions already exposed (it need not be an initial segment).
A reference permutation `base` records a possible list of answers there. Its unseen
values merely name the unused labels. Thus every actual prefix with at least one
completion can be represented this way.
-/

namespace Lean01.UniformCompletion

open Finset

variable {α : Type*} [DecidableEq α]

abbrev Remaining (S : Finset α) := {i : α // i ∉ S}

abbrev FullCompletion (S : Finset α) (base : Equiv.Perm α) :=
  {w : Equiv.Perm α // ∀ i ∈ S, w i = base i}

/-- A permutation of the unexposed positions extends uniquely to a full labeling
consistent with the specified prefix, via the reference labeling. -/
def completionEquiv (S : Finset α) (base : Equiv.Perm α) :
    Equiv.Perm (Remaining S) ≃ FullCompletion S base :=
  (Equiv.Perm.subtypeEquivSubtypePerm (fun i => i ∉ S)).trans
    { toFun := fun w => ⟨w.val.trans base, fun i hi => by
        simp [w.property i (not_not_intro hi)]⟩
      invFun := fun w => ⟨w.val.trans base.symm, fun i hi => by
        simp [w.property i (not_not.mp hi)]⟩
      left_inv := fun w => by
        apply Subtype.ext
        ext i
        simp
      right_inv := fun w => by
        apply Subtype.ext
        ext i
        simp }

@[simp] theorem completionEquiv_apply_unseen (S : Finset α) (base : Equiv.Perm α)
    (w : Equiv.Perm (Remaining S)) (i : Remaining S) :
    (completionEquiv S base w).val i = base ((w i).val) := by
  change base ((Equiv.Perm.ofSubtype w) i) = _
  rw [Equiv.Perm.ofSubtype_apply_coe]

/-- After identifying the unused labels using `base`, this is the true unknown
label of position `i` for each full completion, expressed as an unused position. -/
def labelAfter (S : Finset α) (base : Equiv.Perm α)
    (w : FullCompletion S base) (i : Remaining S) : Remaining S :=
  (completionEquiv S base).symm w i

theorem labelAfter_spec (S : Finset α) (base : Equiv.Perm α)
    (w : FullCompletion S base) (i : Remaining S) :
    base (labelAfter S base w i).val = w.val i := by
  rw [labelAfter, ← completionEquiv_apply_unseen, Equiv.apply_symm_apply]

variable {β : Type*} [DecidableEq β] [Fintype α] [Fintype β]

/-- The actual labels of a pair of unexposed positions under fixed reference
permutations. Its image comprises exactly the unused row-column rectangle. -/
def actualCell {S : Finset α} {T : Finset β}
    (baseR : Equiv.Perm α) (baseC : Equiv.Perm β) (p : Remaining S × Remaining T) :
    α × β := (baseR p.1, baseC p.2)

omit [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] in
private theorem actualCell_injective {S : Finset α} {T : Finset β}
    (baseR : Equiv.Perm α) (baseC : Equiv.Perm β) :
    Function.Injective (actualCell (S := S) (T := T) baseR baseC) := by
  intro p q h
  exact Prod.ext (Subtype.ext (baseR.injective (congrArg Prod.fst h)))
    (Subtype.ext (baseC.injective (congrArg Prod.snd h)))

/-- Queries outside the unused rectangle are discarded. -/
def remainingQueries (S : Finset α) (T : Finset β)
    (baseR : Equiv.Perm α) (baseC : Equiv.Perm β) (q : Finset (α × β)) :
    Finset (Remaining S × Remaining T) :=
  univ.filter (fun p => actualCell baseR baseC p ∈ q)

theorem remainingQueries_card_le (S : Finset α) (T : Finset β)
    (baseR : Equiv.Perm α) (baseC : Equiv.Perm β) (q : Finset (α × β)) :
    (remainingQueries S T baseR baseC q).card ≤ q.card :=
  card_le_card_of_injOn (actualCell baseR baseC)
    (fun _ h => (mem_filter.mp h).2)
    (actualCell_injective baseR baseC).injOn

abbrev FullWorld (S : Finset α) (T : Finset β)
    (baseR : Equiv.Perm α) (baseC : Equiv.Perm β) :=
  FullCompletion S baseR × FullCompletion T baseC

/-- An edge in the unexposed domain hits an actual, possibly unrestricted batch. -/
def fullBatchHits (S : Finset α) (T : Finset β)
    (baseR : Equiv.Perm α) (baseC : Equiv.Perm β)
    (edges : Finset (Remaining S × Remaining T)) (q : Finset (α × β)) :
    Finset (FullWorld S T baseR baseC) := by
  classical
  exact univ.filter (fun w : FullWorld S T baseR baseC =>
    ∃ p ∈ edges, ((w.1.val p.1.val, w.2.val p.2.val) : α × β) ∈ q)

private def pairEquiv (S : Finset α) (T : Finset β)
    (baseR : Equiv.Perm α) (baseC : Equiv.Perm β) :=
  Equiv.prodCongr (completionEquiv S baseR) (completionEquiv T baseC)

/-- Conditional batch bound in the *original*, independent full-permutation
model, after both exposed prefixes have been fixed. No independence is required
between distinct remaining edges. A prefix is represented by any one full
labeling extending it; choosing another changes neither the experiment nor
the probability bound. -/
theorem full_batch_count (S : Finset α) (T : Finset β)
    (baseR : Equiv.Perm α) (baseC : Equiv.Perm β)
    (edges : Finset (Remaining S × Remaining T)) (q : Finset (α × β)) :
    (fullBatchHits S T baseR baseC edges q).card * Fintype.card (Remaining S × Remaining T) ≤
      (edges.card * q.card) * Fintype.card (FullWorld S T baseR baseC) := by
  classical
  let e := pairEquiv S T baseR baseC
  let localQ := remainingQueries S T baseR baseC q
  have transport : (CollisionBound.collisions edges localQ).card =
      (fullBatchHits S T baseR baseC edges q).card := by
    apply card_equiv e
    intro w
    simp only [CollisionBound.collisions, mem_biUnion, CollisionBound.hitAt, mem_filter,
      mem_univ, true_and, fullBatchHits]
    have cell (p : Remaining S × Remaining T) :
        CollisionBound.endpoint p w ∈ localQ ↔
          (((e w).1.val p.1.val), ((e w).2.val p.2.val)) ∈ q := by
      change _ ∈ univ.filter _ ↔
        (((completionEquiv S baseR w.1).val p.1.val),
         ((completionEquiv T baseC w.2).val p.2.val)) ∈ q
      rw [mem_filter]
      simp only [mem_univ, true_and, completionEquiv_apply_unseen]
      rfl
    constructor
    · rintro ⟨p, hp, h⟩
      exact ⟨p, hp, (cell p).mp h⟩
    · rintro ⟨p, hp, h⟩
      exact ⟨p, hp, (cell p).mpr h⟩
  rw [← transport, ← Fintype.card_congr e]
  exact (CollisionBound.batch_count edges localQ).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (remainingQueries_card_le S T baseR baseC q)))

/-- As a finite subset of the full permutation product, rather than a subtype. -/
def wholeFiber (S : Finset α) (T : Finset β)
    (br : Equiv.Perm α) (bc : Equiv.Perm β) : Finset (Equiv.Perm α × Equiv.Perm β) := by
  classical
  exact univ.filter (fun w : Equiv.Perm α × Equiv.Perm β =>
    (∀ i ∈ S, w.1 i = br i) ∧ (∀ j ∈ T, w.2 j = bc j))

def forgetPrefix {S : Finset α} {T : Finset β}
    {br : Equiv.Perm α} {bc : Equiv.Perm β} (w : FullWorld S T br bc) :
    Equiv.Perm α × Equiv.Perm β := (w.1.val, w.2.val)

/-- Replacing a set conditioned on the prefix by the corresponding subtype
does not change the number of outcomes satisfying any event `P`. -/
theorem filter_wholeFiber_card (S : Finset α) (T : Finset β)
    (br : Equiv.Perm α) (bc : Equiv.Perm β) (P : Equiv.Perm α × Equiv.Perm β → Prop)
    [DecidablePred P] :
    ((wholeFiber S T br bc).filter P).card =
    (univ.filter (fun w : FullWorld S T br bc => P (forgetPrefix w))).card := by
  classical
  symm
  apply card_bij (fun w _ => forgetPrefix w)
  · intro w hw
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, w.1.property, w.2.property⟩,
      (mem_filter.mp hw).2⟩
  · intro u _ v _ h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  · intro w hw
    obtain ⟨hfix, hP⟩ := mem_filter.mp hw
    obtain ⟨_, hr, hc⟩ := mem_filter.mp hfix
    refine ⟨(⟨w.1, hr⟩, ⟨w.2, hc⟩), mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    exact hP

/-- A specified unseen edge hits a specified full-matrix cell with conditional
probability at most one divided by the size of the remaining rectangle. -/
theorem full_cell_count (S : Finset α) (T : Finset β)
    (br : Equiv.Perm α) (bc : Equiv.Perm β)
    (i : Remaining S) (j : Remaining T) (q : α × β) :
    ((wholeFiber S T br bc).filter (fun w => (w.1 i.val, w.2 j.val) = q)).card *
      Fintype.card (Remaining S × Remaining T) ≤ (wholeFiber S T br bc).card := by
  classical
  have total : (wholeFiber S T br bc).card = Fintype.card (FullWorld S T br bc) := by
    simpa using filter_wholeFiber_card S T br bc (fun _ => True)
  rw [total, filter_wholeFiber_card]
  have hsingle : fullBatchHits S T br bc {(i, j)} {q} = univ.filter
      (fun w : FullWorld S T br bc => ((forgetPrefix w).1 i.val, (forgetPrefix w).2 j.val) = q) := by
    ext w
    rw [mem_filter]
    simp [fullBatchHits, forgetPrefix]
  have h := full_batch_count S T br bc {(i, j)} {q}
  rw [hsingle] at h
  simpa only [card_singleton, Nat.one_mul] using h

private def sideFiber (S : Finset α) (br : Equiv.Perm α) : Finset (Equiv.Perm α) := by
  classical
  exact univ.filter (fun w => ∀ i ∈ S, w i = br i)

private theorem wholeFiber_product (S : Finset α) (T : Finset β)
    (br : Equiv.Perm α) (bc : Equiv.Perm β) :
    wholeFiber S T br bc = (sideFiber S br) ×ˢ (sideFiber T bc) := by
  ext w
  simp [wholeFiber, sideFiber]

/-- Only the row needs to be unexposed. The column prefix may exhaust all its
labels. This is the marginal needed when locating the marked terminal row. -/
theorem full_row_count (S : Finset α) (T : Finset β)
    (br : Equiv.Perm α) (bc : Equiv.Perm β) (i : Remaining S) (q : α) :
    ((wholeFiber S T br bc).filter (fun w => w.1 i.val = q)).card *
      Fintype.card (Remaining S) ≤ (wholeFiber S T br bc).card := by
  classical
  have h := full_cell_count S (∅ : Finset Unit) br (Equiv.refl Unit)
    i ⟨(), by simp⟩ (q, ())
  have eqfilter : ((wholeFiber S (∅ : Finset Unit) br (Equiv.refl Unit)).filter
      (fun w => (w.1 i.val, w.2 ()) = (q, ()))) =
      ((sideFiber S br).filter (fun w => w i.val = q)) ×ˢ sideFiber ∅ (Equiv.refl Unit) := by
    ext w
    simp only [mem_filter, wholeFiber_product, mem_product, Prod.mk.injEq]
    simp [and_assoc, and_comm, and_left_comm]
  rw [eqfilter, wholeFiber_product, card_product, card_product] at h
  have singleton : (sideFiber ∅ (Equiv.refl Unit)).card = 1 := by simp [sideFiber]
  have hrows : ((sideFiber S br).filter (fun w => w i.val = q)).card *
      Fintype.card (Remaining S) ≤ (sideFiber S br).card := by
    simpa [singleton] using h
  rw [wholeFiber_product, filter_product_left (fun w : Equiv.Perm α => w i.val = q),
    card_product, card_product]
  rw [Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ hrows

/-- For an unused target row *and* an unused target column the earlier
inequality is actually equality. Thus, conditional on the fixed prefixes, the
two labels are exactly uniform on the entire remaining rectangle. -/
theorem full_cell_exact (S : Finset α) (T : Finset β)
    (br : Equiv.Perm α) (bc : Equiv.Perm β)
    (i u : Remaining S) (j v : Remaining T) :
    ((wholeFiber S T br bc).filter (fun w => (w.1 i.val, w.2 j.val) = (br u.val, bc v.val))).card *
      Fintype.card (Remaining S × Remaining T) = (wholeFiber S T br bc).card := by
  classical
  have total : (wholeFiber S T br bc).card = Fintype.card (FullWorld S T br bc) := by
    simpa using filter_wholeFiber_card S T br bc (fun _ => True)
  let e := pairEquiv S T br bc
  let test (w : FullWorld S T br bc) :=
    ((forgetPrefix w).1 i.val, (forgetPrefix w).2 j.val) = (br u.val, bc v.val)
  have transport : (CollisionBound.hitAt (i, j) {(u, v)}).card =
      (univ.filter test).card := by
    apply card_equiv e
    intro w
    simp only [CollisionBound.hitAt, mem_filter, mem_univ, true_and, mem_singleton]
    change CollisionBound.endpoint (i, j) w = (u, v) ↔
      (((completionEquiv S br w.1).val i.val), ((completionEquiv T bc w.2).val j.val)) =
        (br u.val, bc v.val)
    rw [completionEquiv_apply_unseen, completionEquiv_apply_unseen]
    exact (actualCell_injective br bc).eq_iff.symm
  rw [total, filter_wholeFiber_card]
  change (univ.filter test).card * _ = _
  rw [← transport, ← Fintype.card_congr e]
  simpa only [card_singleton, one_mul] using
    (CollisionBound.hitAt_count (i,j) {(u,v)})

end Lean01.UniformCompletion
