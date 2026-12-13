import Q5Channel

namespace Review
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M r t k K T : ℕ} {X Y I : Type} {q e q' e' c : ℝ}

open Review.Engine
variable {b L P d : ℝ}

def Quest (r : ℕ) (p : Grid n J → ℝ) (f : Grid n J → X → ℕ → ℝ) :=
  ∀ w : Grid n J → ℝ, (∀ a,0 ≤ w a) → ∃ P : Plan n J r X,
    E w (fun a => f a (P.out a) (paid P.ask a r)) ≤ E w p

variable {p p' : Grid n J → ℝ}
variable {f : Grid n J → X → ℕ → ℝ} {g : Grid n J → Y → ℕ → ℝ}
theorem Quest.pure (x : X) (h : ∀ a,f a x 0 ≤ p a) : Quest r p f := by
  intro w hw
  refine ⟨⟨fun _ _ => ∅,fun _ => x,fun _ _ _ _ _ => rfl,fun _ _ _ => rfl⟩,?_⟩
  exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (by simpa [paid] using h a) (hw a)

theorem Quest.bind (op : Quest r p f)
    (step : ∀ x i,Quest t (fun a => f a x i) (fun a y j => g a y (i+j))) :
    Quest (r+t) p g := by
  intro w hw
  obtain ⟨P,hp⟩ := op w hw
  let V := P.record
  let w' (x : X × ℕ) a := if V.out a = x then w a else 0
  choose F hf using fun x : X × ℕ => step x.1 x.2 (w' x)
    (fun a => ite_nonneg (hw a) le_rfl)
  refine ⟨V.bind F,le_trans ?_ hp⟩
  let W := univ.image V.out
  have mem a : V.out a ∈ W := mem_image_of_mem _ (mem_univ _)
  have total := sum_le_sum (s:=W) (fun x _ => hf x)
  unfold E at total
  conv_rhs at total => rw [sum_comm]
  conv_lhs at total => rw [sum_comm]
  simp only [w',ite_mul,zero_mul,sum_ite_eq,mem,if_true] at total
  apply le_trans _ total
  apply le_of_eq
  apply sum_congr rfl
  intro a _
  simp only [Plan.bind,splice_paid]
  rfl

theorem Quest.then_cost {S : Grid n J → Prop} {h : Grid n J → X → ℝ}
    (op : On S r c p h) (u : X → Y)
    (bound : ∀ a, (∀ x i,g a (u x) i ≤ p' a) ∨
      S a ∧ ∀ x i,g a (u x) i - p' a ≤ h a x + c*i - p a) :
    Quest r p' g := by
  intro w hw
  let A a := ∀ x i,g a (u x) i ≤ p' a
  let v a := if A a then 0 else w a
  obtain ⟨P,hp⟩ := op v (fun a => ite_nonneg le_rfl (hw a))
    (fun a nz => ((bound a).resolve_left (fun y => nz (if_pos y))).1)
  refine ⟨⟨P.ask,u ∘ P.out,P.step,fun a b e => congrArg u (P.obs a b e)⟩,?_⟩
  apply sub_nonpos.mp
  rw [←E_sub]
  have h0 := sub_nonpos.mpr hp
  rw [←E_sub] at h0
  apply le_trans _ h0
  apply sum_le_sum
  intro a _
  dsimp only [v,Function.comp_apply]
  by_cases y : A a
  · rw [if_pos y,zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (hw a) (sub_nonpos.mpr (y _ _))
  rw [if_neg y]
  exact mul_le_mul_of_nonneg_left (((bound a).resolve_left y).2 _ _) (hw a)

#print axioms Quest.bind
#print axioms Quest.then_cost
end
end Review

