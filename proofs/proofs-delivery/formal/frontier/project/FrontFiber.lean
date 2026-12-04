import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Exact conditional counting for independently uniform hidden coordinates.
The law is the counting measure on the full dependent product. -/
namespace Paper01.FrontFiber

open Finset
open scoped Classical

variable {I : Type*} [Fintype I] {Z : I → Type*} [∀ i, Fintype (Z i)]

def KeyEq (S : Finset I) (u w : ∀ i, Z i) : Prop := ∀ i ∈ S, u i = w i

noncomputable def key (S : Finset I) (u : ∀ i, Z i) : ∀ i, Option (Z i) :=
  fun i => if i ∈ S then some (u i) else none

omit [Fintype I] [∀ i, Fintype (Z i)] in
theorem key_eq {S : Finset I} {u w : ∀ i, Z i} :
    key S u = key S w ↔ KeyEq S u w := by
  constructor
  · intro h i hi
    simpa [key, hi] using congrFun h i
  · intro h
    funext i
    by_cases hi : i ∈ S <;> simp [key, hi, h i]

private noncomputable def coord (S : Finset I) (u : ∀ i, Z i) (i : I) : Finset (Z i) :=
  if i ∈ S then {u i} else univ

private theorem box (S : Finset I) (u : ∀ i, Z i) :
    (univ.filter (fun w => KeyEq S w u)) = Fintype.piFinset (coord S u) := by
  classical
  apply Finset.ext
  intro w
  constructor
  · intro h
    have hw := (Finset.mem_filter.mp h).2
    apply Fintype.mem_piFinset.mpr
    intro i
    by_cases hi : i ∈ S
    · simpa [coord, hi] using hw i hi
    · simp [coord, hi]
  · intro h
    apply Finset.mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    intro i hi
    simpa [coord, hi] using (Fintype.mem_piFinset.mp h i)

omit [∀ i, Fintype (Z i)] in
private theorem one_box (s : ∀ i, Finset (Z i)) (i : I) (x : Z i) (hx : x ∈ s i) :
    ((Fintype.piFinset s).filter (fun w => w i = x)).card * (s i).card =
      (Fintype.piFinset s).card := by
  classical
  rw [Fintype.card_filter_piFinset_eq_of_mem s i hx, Fintype.card_piFinset]
  exact prod_erase_mul _ _ (mem_univ i)

theorem card_one (S : Finset I) (u : ∀ i, Z i) {i : I} (hi : i ∉ S) (x : Z i) :
    (univ.filter (fun w => KeyEq S w u ∧ w i = x)).card * Fintype.card (Z i) =
      (univ.filter (fun w => KeyEq S w u)).card := by
  classical
  have h := one_box (coord S u) i x (by simp [coord, hi])
  rw [← box, filter_filter] at h
  simpa [coord, hi] using h

theorem card_two (S : Finset I) (u : ∀ i, Z i) {i j : I} (hi : i ∉ S) (hj : j ∉ S)
    (hne : i ≠ j) (x : Z i) (y : Z j) :
    (univ.filter (fun w => KeyEq S w u ∧ w i = x ∧ w j = y)).card *
        (Fintype.card (Z i) * Fintype.card (Z j)) =
      (univ.filter (fun w => KeyEq S w u)).card := by
  classical
  let s := coord S u
  have hx : x ∈ s i := by simp [s, coord, hi]
  have hy : y ∈ (Function.update s i {x}) j := by simp [hne.symm, s, coord, hj]
  have a := one_box s i x hx
  have b := one_box (Function.update s i {x}) j y hy
  rw [Fintype.piFinset_update_singleton_eq_filter_piFinset_eq s i hx] at b
  rw [show Fintype.piFinset s = _ from (box S u).symm, filter_filter, filter_filter] at b
  rw [show Fintype.piFinset s = _ from (box S u).symm, filter_filter] at a
  simp only [Function.update_of_ne hne.symm, s, coord, if_neg hi, if_neg hj, card_univ] at a b
  simp only [filter_filter] at b
  rw [← a, ← b]
  ring

theorem cell_two (S : Finset I) (u : ∀ i, Z i) {i j : I} (hi : i ∉ S) (hj : j ∉ S)
    (hne : i ≠ j) (x : Z i) (y : Z j) (hit : (∀ i, Z i) → Prop)
    (witness : ∀ w, KeyEq S w u → hit w → w i = x ∧ w j = y) :
    ((univ.filter (fun w => KeyEq S w u ∧ hit w)).card : ℝ) ≤
      (univ.filter (fun w => KeyEq S w u)).card *
        (1 / ((Fintype.card (Z i) : ℝ) * Fintype.card (Z j))) := by
  classical
  have sub : univ.filter (fun w => KeyEq S w u ∧ hit w) ⊆
             univ.filter (fun w => KeyEq S w u ∧ w i = x ∧ w j = y) := by
    intro w hw
    obtain ⟨_,hw1,hw2⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨mem_univ _, hw1, witness w hw1 hw2⟩
  have : Nonempty (Z i) := ⟨x⟩
  have : Nonempty (Z j) := ⟨y⟩
  apply le_trans (Nat.cast_le.mpr (card_le_card sub))
  rw [mul_one_div, le_div_iff₀ (by positivity)]
  exact_mod_cast (card_two S u hi hj hne x y).le

end Paper01.FrontFiber
