import Edge2AdviceBoard

namespace Edge2.Advice
open Finset
noncomputable section
variable {n K : ℕ} {G I J : Type} [Fintype G] [Fintype I] [Fintype J]

def standard (hK : 0 < K) (h : K ≤ n) : Public n K where
  row c := Fin.castLE h c
  cls j := ⟨j.val % K,Nat.mod_lt _ hK⟩

theorem put (hK : 0 < K) (h : K ≤ n) (c : Fin K) (i : Fin (n/K)) :
    ∃ j : Fin n, (standard hK h).cls j = c ∧ j.val/K = i.val := by
  have hi : K*(i.val+1) ≤ n := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hK).mp i.isLt
  rw [mul_add,mul_one] at hi
  refine ⟨⟨c.val+K*i.val,by omega⟩,?_,?_⟩
  · exact Fin.ext (by simp [standard,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt c.isLt])
  · simp [Nat.add_mul_div_left _ _ hK,Nat.div_eq_of_lt c.isLt]
theorem size (hK : 0 < K) (h : K ≤ n) (c : Fin K) :
    let S := {j // (standard hK h).cls j = c}
    n/K ≤ Fintype.card S ∧ Fintype.card S ≤ n/K+1 := by
  intro S
  let t : S → ℕ := fun j => j.val.val/K
  have inj : Function.Injective t := by
    intro x y eq
    have e : x.val.val%K = y.val.val%K := congrArg Fin.val (x.property.trans y.property.symm)
    have d : x.val.val/K = y.val.val/K := eq
    apply Subtype.ext
    apply Fin.ext
    rw [← Nat.mod_add_div x.val.val K,e,d,Nat.mod_add_div]
  let f : S → Fin (n/K+1) := fun j => ⟨t j,Nat.lt_succ_of_le (Nat.div_le_div_right j.val.isLt.le)⟩
  choose j hj eq using put hK h c
  let g : Fin (n/K) → S := fun i => ⟨j i,hj i⟩
  constructor
  · have ig : Function.Injective g := by
      intro i k e
      apply Fin.ext
      rw [← eq i,← eq k]
      exact congrArg t e
    simpa using Fintype.card_le_of_injective g ig
  · have ii : Function.Injective f := fun _ _ e => inj (congrArg Fin.val e)
    simpa using Fintype.card_le_of_injective f ii

theorem arrange [Nonempty J] (hK : 0 < K) (h : K ≤ n) (group : Fin K → G)
    (nr : K + Fintype.card G * Fintype.card I ≤ n) (nc : Fintype.card J ≤ n/K) :
    ∃ b : Blocks (standard hK h) G I J, b.group = group := by
  let e := Fintype.equivFin (G × I)
  let r : Fin n → Fin K ⊕ G × I := fun i =>
    if a : i.val < K then .inl ⟨i.val,a⟩ else
    if b : i.val-K < Fintype.card (G × I) then .inr (e.symm ⟨i.val-K,b⟩) else .inl ⟨0,hK⟩
  let t := Fintype.equivFin J
  let z : Fin n → J := fun j => if b : j.val/K < Fintype.card J
    then t.symm ⟨j.val/K,b⟩ else Classical.arbitrary J
  have a (c : Fin K) : r ((standard hK h).row c) = .inl c := by
    simp [r,standard,c.isLt]
  refine ⟨⟨group,r,z,?_,a,?_⟩,rfl⟩
  · rintro ⟨c,v⟩
    obtain ⟨j,ej,hj⟩ := put hK h c ⟨(t v).val,lt_of_lt_of_le (t v).isLt nc⟩
    refine ⟨j,Prod.ext ej ?_⟩
    change z j = v
    change j.val/K = (t v).val at hj
    simp [z,hj]
  · rintro (c|u)
    · exact ⟨_,a c⟩
    have eu := (e u).isLt
    rw [← Fintype.card_prod] at nr
    refine ⟨⟨K+(e u).val,by omega⟩,?_⟩
    simp [r]
    simpa using eu
#print axioms arrange
#print axioms size
end
end Edge2.Advice