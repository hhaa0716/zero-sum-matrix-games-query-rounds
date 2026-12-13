import Q5Plan

namespace Review
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M r t k : ℕ} {X Y I : Type} {q e q' e' : ℝ}

variable {R : Grid n J → X → Prop} {S : Grid n J → Y → Prop}

theorem Can.map (op : Can r q e R) (f : X → Y)
    (imp : ∀ a x, R a x → S a (f x)) : Can r q e S := by
  intro w hw
  obtain ⟨P,hp⟩ := op w hw
  let P' : Plan n J r Y := ⟨P.ask,f ∘ P.out,P.step,fun a b h => congrArg f (P.obs a b h)⟩
  refine ⟨P',le_trans ?_ hp⟩
  apply sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ (hw a)
  simp only [Plan.bad,P',Function.comp_apply]
  split <;> split <;> norm_num
  rename_i h h'
  exact h ⟨h'.1,imp _ _ h'.2⟩

theorem Can.pad (op : Can r q e R) (h : r ≤ t) : Can t q e R := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have wait (x : X) : Can k 0 0 (fun a y => R a x → R a y) := by
    intro w _
    refine ⟨⟨fun _ _ => ∅,fun _ => x,fun _ _ _ _ _ => rfl,fun _ _ _ => rfl⟩,?_⟩
    simp [Plan.bad,E,paid]
  simpa using op.bind (S:=R) wait

theorem Can.trivial (x:X) (hq : 0 ≤ q) (he : 0 ≤ e) (h : ∀ a,R a x) : Can r q e R :=
  ((Can.pure x h).pad (Nat.zero_le r)).mono hq he (fun _ _ => id)

theorem Can.of_prob (he : 0 ≤ e)
    (h : ∀ p : Grid n J → ℝ, Prob p → ∃ P : Plan n J r X, E p (P.bad q R) ≤ e) :
    Can r q e R := by
  intro w hw
  let W := ∑ a,w a
  by_cases pos : 0 < W
  · let p := fun a => w a / W
    have hp : Prob p := ⟨fun a => div_nonneg (hw a) pos.le,by
      dsimp only [p]
      rw [← sum_div]
      exact div_self pos.ne'⟩
    obtain ⟨P,hP⟩ := h p hp
    refine ⟨P,?_⟩
    simp only [E,p,div_mul_eq_mul_div,←sum_div] at hP
    rw [mul_comm]
    exact (div_le_iff₀ pos).mp hP
  obtain ⟨P,_⟩ := h _ (single_mem_stdSimplex ℝ (Classical.arbitrary (Grid n J)))
  refine ⟨P,le_trans ?_ (mul_nonneg (sum_nonneg fun a _ => hw a) he)⟩
  apply sum_nonpos
  intro a _
  have z : w a ≤ 0 := le_trans (single_le_sum (fun i _ => hw i) (mem_univ a))
    (le_of_not_gt pos)
  rw [le_antisymm z (hw a),zero_mul]

theorem Can.subgame (op : Can r q e R)
    (atCell : Cell n → Cell m) :
    Can r q e (fun a : Grid m J => R (a ∘ atCell)) := by
  let pull := fun a : Grid m J => a ∘ atCell
  intro w hw
  let v := fun b => ∑ a, if pull a = b then w a else 0
  obtain ⟨P,hp⟩ := op v (fun b => sum_nonneg fun a _ => ite_nonneg (hw a) le_rfl)
  let ask := fun a i => (P.ask (pull a) i).image atCell
  have old (a b) (i) (h : agree ask a b i) : agree P.ask (pull a) (pull b) i :=
    fun j hj c hc => h j hj _ (mem_image_of_mem _ hc)
  let P' : Plan m J r X := ⟨ask,P.out ∘ pull,fun i hi a b h =>
    congrArg (Finset.image atCell) (P.step i hi _ _ (old _ _ _ h)),
    fun a b h => P.obs _ _ (old a b _ h)⟩
  refine ⟨P',?_⟩
  have mass : ∑ b,v b = ∑ a,w a := by
    unfold v
    rw [sum_comm]
    simp
  rw [mass] at hp
  apply le_trans _ hp
  unfold E v
  simp only [sum_mul]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun b a =>
    (if pull a = b then w a else 0) * P.bad q R b)]
  apply sum_le_sum
  intro a _
  simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true]
  apply mul_le_mul_of_nonneg_left _ (hw a)
  unfold Plan.bad
  split <;> split <;> norm_num
  rename_i h h'
  refine h ⟨le_trans (Nat.cast_le.mpr ?_) h'.1,h'.2⟩
  exact sum_le_sum (fun i _ => card_image_le)

#print axioms Can.map
#print axioms Can.pad
#print axioms Can.trivial
#print axioms Can.subgame
#print axioms Can.of_prob
end
end Review

