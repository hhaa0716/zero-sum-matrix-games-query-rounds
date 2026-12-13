import Q5Aim

namespace Review
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M r t k K T : ℕ} {X Y I : Type} {q e q' e' c : ℝ}


variable {b L P d : ℝ}

variable {p p' : Grid n J → ℝ} {f f' : Grid n J → X → ℝ} {g : Grid n J → Y → ℝ}

/-- The penalty may depend on the input itself. The witness remains a causal plan. -/
def On (S : Grid n J → Prop) (r : ℕ) (c : ℝ) (p : Grid n J → ℝ) (f : Grid n J → X → ℝ) :=
  ∀ w : Grid n J → ℝ, (∀ a,0 ≤ w a) → (∀ a,w a≠0 → S a) → ∃ P : Plan n J r X,
    E w (fun a => f a (P.out a) + c*paid P.ask a r) ≤ E w p

variable {S : Grid n J → Prop}

theorem Aim.onDomain (S : Grid n J → Prop) (h : Aim r c p f) : On S r c p f :=
  fun w hw _ => h w hw

theorem On.pure (x : X) (h : ∀ a,S a → f a x ≤ p a) : On S r c p f := by
  intro w hw supp
  refine ⟨⟨fun _ _ => ∅,fun _ => x,fun _ _ _ _ _ => rfl,fun _ _ _ => rfl⟩,?_⟩
  apply sum_le_sum
  intro a _
  by_cases y : w a=0
  · simp [y]
  simpa [paid] using mul_le_mul_of_nonneg_left (h a (supp a y)) (hw a)

theorem On.convert (op : On S r c p f) (u : X → Y)
    (h : ∀ a,S a → ∀ x,g a (u x) - p' a ≤ f a x - p a) : On S r c p' g := by
  intro w hw supp
  obtain ⟨P,hp⟩ := op w hw supp
  refine ⟨⟨P.ask,u ∘ P.out,P.step,fun a b e => congrArg u (P.obs a b e)⟩,?_⟩
  apply sub_nonpos.mp
  rw [←E_sub]
  have h0 := sub_nonpos.mpr hp
  rw [←E_sub] at h0
  apply le_trans _ h0
  apply sum_le_sum
  intro a _
  by_cases y : w a=0
  · simp [y]
  apply mul_le_mul_of_nonneg_left _ (hw a)
  dsimp only [Function.comp_apply]
  linarith [h a (supp a y) (P.out a)]

theorem On.bind (op : On S r c p f) (step : ∀ x,On S t c (fun a => f a x) g) :
    On S (r+t) c p g := by
  intro w hw supp
  obtain ⟨P,hp⟩ := op w hw supp
  let w' (x : X) a := if P.out a = x then w a else 0
  choose F hf using fun x => step x (w' x) (fun a => ite_nonneg (hw a) le_rfl)
    (fun a nz => supp a (fun eq => nz (by simp [w',eq])))
  refine ⟨P.bind F,le_trans ?_ hp⟩
  let W := univ.image P.out
  have mem a : P.out a ∈ W := mem_image_of_mem _ (mem_univ _)
  have total := sum_le_sum (s:=W) (fun x _ => hf x)
  unfold E at total
  conv_rhs at total => rw [sum_comm]
  conv_lhs at total => rw [sum_comm]
  simp only [w',ite_mul,zero_mul,sum_ite_eq,mem,if_true] at total
  have both := add_le_add_left total (E w (fun a => c*paid P.ask a r))
  simp only [E,←sum_add_distrib] at both
  apply le_trans _ (both.trans (le_of_eq ?_))
  · apply le_of_eq;apply sum_congr rfl
    intro a _
    simp only [Plan.bind,splice_paid,Nat.cast_add]
    simp only [paid]
    ring
  apply sum_congr rfl
  intro a _
  ring

theorem On.truncate {g : Grid n J → X × ℕ → ℝ} (op : On S r c p f)
    (h : ∀ a, (∀ x i,g a (x,i) ≤ p' a) ∨
      S a ∧ ∀ x i,g a (x,i) - p' a ≤ f a x + c*i - p a) : Aim r 0 p' g := by
  intro w hw
  let A a := ∀ x i,g a (x,i) ≤ p' a
  let v a := if A a then 0 else w a
  obtain ⟨P,hp⟩ := op v (fun a => ite_nonneg le_rfl (hw a))
    (fun a nz => ((h a).resolve_left (fun y => nz (if_pos y))).1)
  refine ⟨P.record,?_⟩
  apply sub_nonpos.mp
  rw [←E_sub]
  have h0 := sub_nonpos.mpr hp
  rw [←E_sub] at h0
  apply le_trans _ h0
  apply sum_le_sum
  intro a _
  simp only [v,Plan.record,zero_mul,add_zero]
  by_cases y : A a
  · rw [if_pos y,zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (hw a) (sub_nonpos.mpr (y _ _))
  rw [if_neg y]
  exact mul_le_mul_of_nonneg_left (((h a).resolve_left y).2 _ _) (hw a)

theorem On.parallel [Fintype I] (hc : 0≤c) (u : I → Grid n J → ℝ)
    (v : I → Grid n J → X → ℝ) (h : ∀ i,On S r c (u i) (v i)) :
    On S r c (fun a => ∑ i,u i a) (fun a (y : I → X) => ∑ i,v i a (y i)) := by
  intro w hw supp
  choose P hp using fun i => h i w hw supp
  let ask : Requests n J := fun a j => univ.biUnion fun i => (P i).ask a j
  have old (i : I) (a b) (k) (e : agree ask a b k) : agree (P i).ask a b k :=
    fun j hj l hl => e j hj l (mem_biUnion.mpr ⟨i,mem_univ _,hl⟩)
  let Q : Plan n J r (I → X) := ⟨ask,fun a i => (P i).out a,
    fun j hj a b e => biUnion_congr rfl (fun i _ => (P i).step _ hj _ _ (old i a b j e)),
    fun a b e => funext (fun i => (P i).obs a b (old i a b _ e))⟩
  refine ⟨Q,?_⟩
  have total := sum_le_sum (s:=univ) (fun i _ => hp i)
  rw [E_sum]
  apply le_trans _ total
  rw [←E_sum w (fun a i => v i a ((P i).out a) + c*paid (P i).ask a r)]
  apply sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ (hw a)
  dsimp only
  rw [sum_add_distrib,←mul_sum]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ hc
  rw [←Nat.cast_sum]
  apply Nat.cast_le.mpr
  unfold paid
  rw [sum_comm (s:=univ)]
  exact sum_le_sum fun j _ => card_biUnion_le


#print axioms On.bind
#print axioms On.parallel
#print axioms On.truncate
end
end Review

