import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

namespace Paper01.NoiseFiber
open Finset

/-- Fixing a coordinate unused by an event partitions its uniform table space
into equally sized fibers. The exhibited equivalence retains the original
coordinate and stores a table with the distinguished value in its place. -/
theorem coord_count {C : Type*} [Fintype C] [DecidableEq C] {d : ℕ}
    (q : C) (a0 : Fin d) (P : (C → Fin d) → Prop) [DecidablePred P]
    (stable : ∀ x y : C → Fin d, (∀ c, c ≠ q → x c = y c) → (P x ↔ P y)) :
    d * (univ.filter (fun z => P z ∧ z q = a0)).card = (univ.filter P).card := by
  let S := univ.filter P
  let F := univ.filter (fun z => P z ∧ z q = a0)
  have invariant (z : C → Fin d) (a : Fin d) :
      P z ↔ P (Function.update z q a) :=
    stable _ _ (fun _ h => (Function.update_of_ne h _ _).symm)
  let e : S ≃ Fin d × F := {
    toFun := fun z => ⟨z.val q, Function.update z.val q a0,
      mem_filter.mpr ⟨mem_univ _, (invariant _ _).mp (mem_filter.mp z.property).2,
        Function.update_self ..⟩⟩
    invFun := fun u => ⟨Function.update u.2.val q u.1, mem_filter.mpr
      ⟨mem_univ _, (invariant _ _).mp (mem_filter.mp u.2.property).2.1⟩⟩
    left_inv := by
      intro z
      apply Subtype.ext
      funext c
      by_cases h : c = q
      · subst c; simp
      · simp [Function.update_of_ne h]
    right_inv := by
      rintro ⟨a,z⟩
      apply Prod.ext
      · exact Function.update_self ..
      · apply Subtype.ext
        funext c
        by_cases h : c = q
        · subst c
          simpa using (mem_filter.mp z.property).2.2.symm
        · simp [Function.update_of_ne h]
  }
  change d * F.card = S.card
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] using
    (Fintype.card_congr e).symm

#print axioms coord_count
end Paper01.NoiseFiber
