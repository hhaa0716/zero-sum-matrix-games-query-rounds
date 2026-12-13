import R5Mask

namespace RoundBudget
open Matched Real Finset Paper01 Paper01.FirstReadNormalForm Paper01.Adaptive
open scoped Classical
noncomputable section
variable {n R : ℕ} {s p q : ℝ}
variable {r z k t j : ℕ} {d : ℝ}
variable (C : Fin n → Fin r → Fin z) (I : Fin r → Fin n) (W : Fin r → Fin z)

def live (t : ℕ) (b : Fin n) := ∀ j : Fin r, j.val < t → C b j = W j
def past (t : ℕ) : Mask n := fun c =>
  ∃ j : Fin r, j.val < t ∧ c.1=I j ∧ live C W j.val c.2 ∧ C c.2 j ≠ W j
def zoneAt (j : Fin r) : Mask n := fun c => c.1=I j ∧ live C W j.val c.2
def fake (j : Fin r) : Mask n := fun c => past C I W j.val c ∨ zoneAt C I W j c
def hidden (j : Fin r) : Mask n := fun c => zoneAt C I W j c ∧ C c.2 j = W j

theorem past_le (j : Fin r) (c) : past C I W (j.val+1) c → fake C I W j c := by
  rintro ⟨l,h,b,k,d⟩
  by_cases a : l.val=j.val
  · obtain rfl := Fin.ext a
    exact Or.inr ⟨b,k⟩
  exact Or.inl ⟨l,by omega,b,k,d⟩

theorem diff_fake (j : Fin r) (c) :
    fake C I W j c → ¬past C I W (j.val+1) c → hidden C I W j c := by
  rintro (⟨l,h,b,k,d⟩|a) f
  · exact (f ⟨l,by omega,b,k,d⟩).elim
  exact ⟨a,by by_contra e; exact f ⟨j,by omega,a.1,a.2,e⟩⟩

theorem live_update (j : Fin r) (hj : t ≤ j.val) (a : Fin z) (b : Fin n) :
    live C (Function.update W j a) t b ↔ live C W t b := by
  have e (l : Fin r) (hl : l.val<t) : Function.update W j a l = W l :=
    Function.update_of_ne (by intro h;subst l;omega) ..
  constructor <;> intro h l hl
  · exact (h l hl).trans (e l hl)
  · exact (h l hl).trans (e l hl).symm

theorem past_row (j : Fin r) (hj : t ≤ j.val) (i : Fin n) :
    past C (Function.update I j i) W t = past C I W t := by
  have e (l : Fin r) (hl : l.val<t) : Function.update I j i l = I l :=
    Function.update_of_ne (by intro h;subst l;omega) ..
  ext c
  constructor <;> rintro ⟨l,h,b,k,d⟩
  · exact ⟨l,h,b.trans (e l h),k,d⟩
  · exact ⟨l,h,b.trans (e l h).symm,k,d⟩

theorem past_digit (j : Fin r) (hj : t ≤ j.val) (a : Fin z) :
    past C I (Function.update W j a) t = past C I W t := by
  have e (l : Fin r) (hl : l.val<t) : Function.update W j a l = W l :=
    Function.update_of_ne (by intro h;subst l;omega) ..
  ext c
  constructor <;> rintro ⟨l,h,b,k,d⟩
  · rw [e l h] at d
    exact ⟨l,h,b,(live_update C W j (by omega) a _).mp k,d⟩
  · refine ⟨l,h,b,(live_update C W j (by omega) a _).mpr k,?_⟩
    rw [e l h]; exact d

theorem fake_row (j l : Fin r) (hj : j.val < l.val) (i : Fin n) :
    fake C (Function.update I l i) W j = fake C I W j := by
  have h : j ≠ l := by intro e;subst j;omega
  unfold fake zoneAt
  rw [past_row C I W l hj.le,Function.update_of_ne h]

theorem fake_digit (j : Fin r) (a : Fin z) :
    fake C I (Function.update W j a) j = fake C I W j := by
  ext c
  unfold fake zoneAt
  rw [past_digit C I W j le_rfl,live_update C W j le_rfl]

theorem hidden_digit (j : Fin r) (a : Fin z) (c : Cell n) :
    hidden C I (Function.update W j a) j c ↔ zoneAt C I W j c ∧ C c.2 j = a := by
  unfold hidden zoneAt
  rw [live_update C W j le_rfl,Function.update_self]

theorem next_digit (j l : Fin r) (hj : l.val=j.val+1) (a : Fin z) (c : Cell n) :
    zoneAt C I (Function.update W j a) l c → c.1=I l ∧ C c.2 j=a := by
  intro h
  exact ⟨h.1,(h.2 j (by omega)).trans (Function.update_self ..)⟩

theorem covered (j : Fin r) (b : Fin n) : ∃ l : Fin r, fake C I W j (I l,b) := by
  by_cases a : live C W j.val b
  · exact ⟨j,Or.inr ⟨rfl,a⟩⟩
  unfold live at a
  push Not at a
  let S := univ.filter (fun l : Fin r => l.val < j.val ∧ C b l ≠ W l)
  have hs : S.Nonempty := by simpa [S,Finset.Nonempty] using a
  let l := S.min' hs
  have e := (mem_filter.mp (S.min'_mem hs)).2
  refine ⟨l,Or.inl ⟨l,e.1,rfl,?_,e.2⟩⟩
  intro i hi
  by_contra f
  exact (show i<l from hi).not_ge (S.min'_le i (mem_filter.mpr ⟨mem_univ _,
    lt_trans hi e.1,f⟩))

#print axioms past_le
#print axioms diff_fake
#print axioms covered
end
end RoundBudget

