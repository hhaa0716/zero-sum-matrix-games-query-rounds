import R5PublicA

namespace PublicRounds
open Edge2 hiding mean avg
open Edge2.Advice Finset Real MeasureTheory Paper01 Paper01.Adaptive Paper01.PathCollision
open Paper01.ValueQueryModel Paper01.FirstReadNormalForm Paper01.Upper.IntervalSolver
open Paper01.FrontBitPay
open scoped Classical
noncomputable section
variable {n N h l m L d K R : ℕ} {s q a : ℝ}
open Filter
universe u


abbrev Partition (K : ℕ) := ∀ n : ℕ, K≤n → Public n K
def population (P : Public n K) (c : Fin K) := Fintype.card {j // P.cls j=c}

def Balanced (F : Partition K) :=
  ∀ n h, (∀ c, (F n h).row c = Fin.castLE h c) ∧
    ∀ c d, population (F n h) c ≤ population (F n h) d + 1

theorem cyclic (hK : 0<K) : Balanced (K:=K) (fun _ h => standard hK h) := by
  intro n h
  refine ⟨fun _ => rfl,fun c d => ?_⟩
  exact (Edge2.Advice.size hK h c).2.trans (Nat.add_le_add_right (Edge2.Advice.size hK h d).1 _)

theorem supply {P : Public n K} (h : ∀ c d, population P c ≤ population P d + 1) (c : Fin K) :
    n/K ≤ population P c := by
  have count : ∑ d, population P d = n := by
    simpa only [Fintype.card_sigma,Fintype.card_fin,population] using
      Fintype.card_congr (Equiv.sigmaFiberEquiv P.cls)
  by_contra! e
  have small (d : Fin K) : population P d ≤ n/K := by linarith only [h d c,e]
  have lt : ∑ d, population P d < ∑ _ : Fin K, n/K :=
    sum_lt_sum (fun d _ => small d) ⟨c,mem_univ _,e⟩
  rw [count,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at lt
  exact lt.not_ge (Nat.mul_div_le n K)

theorem arrange_any {F : Partition K} (good : Balanced F) (hK : 0<K) (h : K≤n)
    {J : Type} [Fintype J] [Nonempty J]
    (nr : K + Fintype.card J ≤ n) (nc : Fintype.card J ≤ n/K) :
    ∃ b : Blocks (F n h) Unit J J, b.group = fun _ => () := by
  let P := F n h
  have inj (c : Fin K) : Nonempty (J ↪ {i // P.cls i=c}) :=
    Function.Embedding.nonempty_of_card_le (nc.trans (supply (good n h).2 c))
  let f (c) := Classical.choice (inj c)
  let z (j : Fin n) := Function.invFun (f (P.cls j)) ⟨j,rfl⟩
  let e := Fintype.equivFin (Unit × J)
  let row : Fin n → Fin K ⊕ Unit × J := fun i =>
    if a : i.val < K then .inl ⟨i.val,a⟩ else
    if b : i.val-K < Fintype.card (Unit × J) then .inr (e.symm ⟨i.val-K,b⟩) else .inl ⟨0,hK⟩
  have a (c : Fin K) : row (P.row c) = .inl c := by
    unfold P
    rw [(good n h).1]
    simp [row,c.isLt]
  refine ⟨⟨fun _ => (),row,z,?_,a,?_⟩,rfl⟩
  · rintro ⟨c,v⟩
    have eq (j : Fin n) (k : Fin K) (g : P.cls j=k) :
        z j = Function.invFun (f k) ⟨j,g⟩ := by subst k;rfl
    refine ⟨(f c v).val,Prod.ext (f c v).property ?_⟩
    change z (f c v).val = v
    rw [eq _ c (f c v).property]
    exact Function.leftInverse_invFun (f c).injective v
  · rintro (c|u)
    · exact ⟨_,a c⟩
    have eu := (e u).isLt
    have sz : Fintype.card (Unit × J) = Fintype.card J := by simp
    refine ⟨⟨K+(e u).val,by omega⟩,?_⟩
    simp [row]
    simpa using eu

#print axioms cyclic
#print axioms supply
#print axioms arrange_any

end
end PublicRounds

