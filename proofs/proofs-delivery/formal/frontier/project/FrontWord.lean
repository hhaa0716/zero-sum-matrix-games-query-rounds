import Mathlib.Data.Fin.Basic

/-! Finite word labels of the nested column sets. A column first has to
match the initial letter to enter a segment. Inside it, the first differing
letter determines the shell and the matching word is the terminal. -/
namespace Paper01.FrontWord

variable {h l m : ℕ}

abbrev Word (l m : ℕ) := Fin (l+1) → Fin m

def Shell (v u : Word l m) (a : Fin l) : Prop :=
  (∀ j : Fin (l+1), j.val ≤ a.val → v j = u j) ∧ v a.succ ≠ u a.succ

private theorem shell_head {v u : Word l m} {a : Fin l} (ha : Shell v u a) :
    v 0 = u 0 := ha.1 0 (Nat.zero_le _)

private theorem shell_unique {v u : Word l m} {a d : Fin l}
    (ha : Shell v u a) (hd : Shell v u d) : a = d := by
  apply Fin.ext
  by_contra! hne
  rcases lt_or_gt_of_ne hne with h|h
  · exact ha.2 (hd.1 a.succ h)
  · exact hd.2 (ha.1 d.succ h)

private theorem all_of_no_shell {v u : Word l m} (h0 : v 0 = u 0)
    (hs : ¬∃ a, Shell v u a) : ∀ j, v j = u j := by
  suffices H : ∀ n : ℕ, ∀ j : Fin (l+1), j.val = n → v j = u j from
    fun j => H j.val j rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro j hj
    cases n with
    | zero => simpa [Fin.ext (b:=0) hj] using h0
    | succ t =>
      have ht : t < l := by have := j.isLt; omega
      let a : Fin l := ⟨t,ht⟩
      have eq : a.succ = j := Fin.ext hj.symm
      by_contra hdiff
      apply hs
      refine ⟨a, fun i hi => ih i.val (by change i.val ≤ t at hi; omega) i rfl, ?_⟩
      rwa [eq]

open scoped Classical in
noncomputable def tag (b : Option (Fin h)) (v : Word l m) (z : Fin h → Word l m) :
    Option (Fin h × Option (Fin l)) :=
  match b with
  | none => none
  | some p =>
    if v 0 = z p 0 then
      if hs : ∃ a, Shell v (z p) a then some (p,some hs.choose) else some (p,none)
    else none

theorem tag_head_iff (b : Option (Fin h)) (v : Word l m) (z : Fin h → Word l m)
    (p : Fin h) :
    (∃ a, tag b v z = some (p,a)) ↔ b = some p ∧ v 0 = z p 0 := by
  classical
  cases b with
  | none => simp [tag]
  | some q =>
    by_cases hx : v 0 = z q 0
    · by_cases hs : ∃ a, Shell v (z q) a
      · simp [tag,hx,hs]; aesop
      · simp [tag,hx,hs]; aesop
    · simp [tag,hx]; aesop

theorem tag_shell_iff (b : Option (Fin h)) (v : Word l m) (z : Fin h → Word l m)
    (p : Fin h) (a : Fin l) :
    tag b v z = some (p,some a) ↔ b = some p ∧ Shell v (z p) a := by
  classical
  constructor
  · intro he
    obtain ⟨rfl,h0⟩ := (tag_head_iff b v z p).mp ⟨_,he⟩
    by_cases hs : ∃ d, Shell v (z p) d
    · simp [tag,h0,hs] at he
      simpa [← he] using hs.choose_spec
    · simp [tag,h0,hs] at he
  · rintro ⟨rfl,ha⟩
    have hs : ∃ d, Shell v (z p) d := ⟨a,ha⟩
    simp [tag,shell_head ha,hs,shell_unique hs.choose_spec ha]

theorem tag_terminal_iff (b : Option (Fin h)) (v : Word l m) (z : Fin h → Word l m)
    (p : Fin h) :
    tag b v z = some (p,none) ↔ b = some p ∧ ∀ j, v j = z p j := by
  classical
  constructor
  · intro he
    obtain ⟨rfl,h0⟩ := (tag_head_iff b v z p).mp ⟨_,he⟩
    by_cases hs : ∃ d, Shell v (z p) d
    · simp [tag,h0,hs] at he
    · exact ⟨rfl,all_of_no_shell h0 hs⟩
  · rintro ⟨rfl,hall⟩
    have hs : ¬∃ d, Shell v (z p) d := fun ⟨d,hd⟩ => hd.2 (hall d.succ)
    simp [tag,hall 0,hs]

theorem tag_none_iff (v : Word l m) (z : Fin h → Word l m) (p : Fin h) :
    tag (some p) v z = none ↔ v 0 ≠ z p 0 := by
  classical
  by_cases hx : v 0 = z p 0
  · obtain ⟨a,ha⟩ := (tag_head_iff (some p) v z p).mpr ⟨rfl,hx⟩
    simp [ha,hx]
  · simp [tag,hx]

@[simp] theorem terminal_self (z : Fin h → Word l m) (p : Fin h) :
    tag (some p) (z p) z = some (p,none) :=
  (tag_terminal_iff _ _ _ _).mpr ⟨rfl,fun _ => rfl⟩

end Paper01.FrontWord
