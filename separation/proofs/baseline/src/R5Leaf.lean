import R5Hidden
import R5Contrast

namespace RoundBudget
open Matched Real Finset Paper01 Paper01.FirstReadNormalForm Paper01.Adaptive
open scoped Classical
noncomputable section
variable {n R : ℕ} {s p q : ℝ}
variable {r z k t j : ℕ} {d : ℝ}
variable (C : Fin n → Fin r → Fin z) (I : Fin r → Fin n) (W : Fin r → Fin z)

theorem maskedLine (p : ℝ) (M : Mask n) (e : Fin n → Cell n) (he : Function.Injective e)
    (f : Fin n → Bool → ℝ) :
    (law p M).E (fun A => exp (∑ j, f j (A (e j)))) =
      ∏ j, (coin (if M (e j) then 1 else p)).E (fun b => exp (f j b)) := by
  let g (c : Cell n) (b : Bool) := ∏ j, if c = e j then exp (f j b) else 1
  have eq (A : Board n) : exp (∑ j, f j (A (e j))) = ∏ c, g c (A c) := by
    unfold g
    rw [Real.exp_sum,prod_comm]
    simp
  simp only [eq]
  unfold law
  rw [Law.independent _ g]
  symm
  apply Fintype.prod_of_injective e he
  · intro c hc
    have h : ∀ j, c ≠ e j := fun j eq => hc ⟨j,eq.symm⟩
    simp [g,h]
  · intro j
    simp [g,he.eq_iff]

/-- The empty support is already charged by the non-strict bad event. -/
theorem maskedThreshold (p : ℝ) (M : Mask n) (e : Fin n → Cell n) (he : Function.Injective e)
    (P : Fin n → Prop) [DecidablePred P] (f : Bool → ℝ) (hs : 0 < s)
    (bound : ∀ j, P j → (coin (if M (e j) then 1 else p)).E (fun b => exp (s/4*f b))
      ≤ exp (-(s^2/8))) :
    (law p M).E (fun A => flag (0 ≤ ∑ j, if P j then f (A (e j)) else 0)) ≤
      ∏ j, tilt s (P j) := by
  let g (j : Fin n) (b : Bool) := s/4*(if P j then f b else 0)
  refine le_trans ?_ ((maskedLine p M e he g).le.trans ?_)
  · apply Law.mono
    intro A
    unfold g
    rw [← mul_sum]
    unfold flag
    split
    · exact Real.one_le_exp_iff.mpr (mul_nonneg (by positivity) (by assumption))
    · exact (exp_pos _).le
  · apply prod_le_prod
    · intro j _
      apply sum_nonneg
      intro b _
      exact mul_nonneg ((coin _).nn _) (exp_pos _).le
    · intro j _
      by_cases h : P j
      · simpa only [g,tilt,if_pos h] using bound j h
      · simp [g,tilt,h]


open Paper01.Upper.IntervalSolver

def largeLeaf (m : ℕ) := ∀ W, m ≤ (univ.filter (live C W r)).card

theorem leafLine (hp : 0<p) (hu : p≤1/2) (i : Fin n) :
    (law p (past C I W r)).E (fun A =>
      flag (0 ≤ ∑ b, if live C W r b then table A i b - 2*p else 0)) ≤
      exp (-(((univ.filter (live C W r)).card:ℝ)*(p^2/8))) := by
  have a := maskedThreshold p (past C I W r) (fun b => (i,b)) (fun _ _ e => (Prod.mk.inj e).2)
    (live C W r) (fun b => Matched.val b - 2*p) hp
    (fun b hb => by
      have h : ¬past C I W r (i,b) := by
        rintro ⟨j,h,_,_,d⟩
        exact d (hb j h)
      rw [if_neg h]
      exact upperBit (d:=2*p) hp.le (by linarith) hp (by linarith) (by linarith) (by linarith))
  apply a.trans
  unfold tilt
  rw [←prod_filter,prod_const,←exp_nat_mul,mul_neg]

theorem leafTail [NeZero n] (hp : 0<p) (hu : p≤1/2) {m : ℕ}
    (big : largeLeaf C m) (sharp : (n:ℝ)*exp (-((m:ℝ)*(p^2/8))) ≤ 1/32) :
    (law p (past C I W r)).E (fun A => flag (2*p < value A)) ≤ 1/32 := by
  let E := fun i (A : Board n) => 0 ≤ ∑ b, if live C W r b then table A i b - 2*p else 0
  have line := (law p (past C I W r)).union E (leafLine C I W hp hu)
  rw [Fintype.card_fin] at line
  apply le_trans _ sharp
  apply le_trans _ (line.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (big W))
      (by positivity : 0≤p^2/8)))) (Nat.cast_nonneg _)))
  apply Law.mono
  intro A
  apply bad_of
  intro h
  obtain ⟨y,hy⟩ := normalized (live C W r) (fun i j => table A i j - 2*p)
    (fun i => lt_of_not_ge (fun e => h ⟨i,e⟩))
  apply not_lt_of_ge
  apply (bounds_value (y:=y) (bounds01 A y).1 ?_).2
  intro i
  have e := hy i
  dsimp only [mean] at e
  simp only [mul_sub,sum_sub_distrib,←sum_mul,y.property.2,one_mul] at e
  exact sub_nonpos.mp e

theorem buildLeaf [NeZero z] {m : ℕ} (h : z^r*m ≤ n) :
    ∃ C : Fin n → Fin r → Fin z, largeLeaf C m := by
  have card : Fintype.card ((Fin r → Fin z) × Fin m) ≤ Fintype.card (Fin n) := by
    simpa [Fintype.card_fun] using h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le card
  let C := fun b => if e : ∃ x, f x = b then e.choose.1 else (fun _ => (0:Fin z))
  refine ⟨C,fun W => ?_⟩
  have id (x) : C (f x) = x.1 := by
    have e : ∃ y, f y=f x := ⟨x,rfl⟩
    unfold C
    rw [dif_pos e,f.injective e.choose_spec]
  have sub : univ.image (fun j : Fin m => f (W,j)) ⊆ univ.filter (live C W r) := by
    intro b hb
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro i _
    rw [id]
  have a := card_le_card sub
  rw [card_image_of_injective _ (fun _ _ eq => (Prod.mk.inj (f.injective eq)).2),
    card_univ,Fintype.card_fin] at a
  exact a

#print axioms leafTail
#print axioms buildLeaf
end
end RoundBudget

