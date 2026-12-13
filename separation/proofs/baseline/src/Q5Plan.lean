import S4Append

namespace Review
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M r t k : ℕ} {X Y I : Type} {q e q' e' : ℝ}

/-- A deterministic finite-grid decision tree with a fixed number of batches. -/
structure Plan (n J r : ℕ) (X : Type) where
  ask : Requests n J
  out : Grid n J → X
  step : causal ask r
  obs : ∀ a b, agree ask a b r → out a = out b

variable {R : Grid n J → X → Prop} {S : Grid n J → Y → Prop}

def Plan.bad (P : Plan n J r X) (q : ℝ) (R : Grid n J → X → Prop) (a : Grid n J) : ℝ :=
  if (paid P.ask a r:ℝ) ≤ q ∧ R a (P.out a) then 0 else 1

def Can (r : ℕ) (q e : ℝ) (R : Grid n J → X → Prop) :=
  ∀ w : Grid n J → ℝ, (∀ a, 0 ≤ w a) →
    ∃ P : Plan n J r X, E w (P.bad q R) ≤ (∑ a, w a)*e

def Plan.one (D : Finset (Cell n)) (out : Grid n J → X)
    (h : ∀ a b, (∀ i ∈ D,board a i = board b i) → out a = out b) : Plan n J 1 X :=
  ⟨fun _ _ => D, out, fun _ _ _ _ _ => rfl, fun a b e => h a b (e 0 (by decide))⟩

def Plan.pure (x : X) : Plan n J 0 X :=
  ⟨fun _ _ => ∅,fun _ => x,fun _ _ _ _ _ => rfl,fun _ _ _ => rfl⟩

def Plan.bind (P : Plan n J r X) (F : X → Plan n J t Y) : Plan n J (r+t) Y where
  ask := splice P.ask (fun a => (F (P.out a)).ask a) r
  out := fun a => (F (P.out a)).out a
  step := by
    apply splice_causal P.step
    intro i hi a b old rest
    rw [← P.obs a b old]
    exact (F (P.out a)).step i hi a b rest
  obs := by
    intro a b e
    rw [← P.obs a b (splice_old e)]
    exact (F (P.out a)).obs a b (splice_rest e)

theorem Can.pure (x:X) (h : ∀ a,R a x) : Can 0 0 0 R := by
  intro w _
  refine ⟨Plan.pure x,?_⟩
  simp [E,Plan.bad,Plan.pure,paid,h]

theorem Can.mono {S : Grid n J → X → Prop} (op : Can r q e R) (hc : q ≤ q') (he : e ≤ e')
    (imp : ∀ a x, R a x → S a x) : Can r q' e' S := by
  intro w hw
  obtain ⟨P,hp⟩ := op w hw
  refine ⟨P,le_trans ?_ (hp.trans (mul_le_mul_of_nonneg_left he
    (sum_nonneg (fun a _ => hw a))))⟩
  apply sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ (hw a)
  unfold Plan.bad
  split <;> split <;> norm_num
  rename_i h h'
  exact h ⟨h'.1.trans hc,imp _ _ h'.2⟩

theorem Can.random [Fintype I] (p : I → ℝ) (hp : Prob p) (P : I → Plan n J r X)
    (h : ∀ a,E p (fun i => (P i).bad q R a) ≤ e) : Can r q e R := by
  intro w hw
  have z : E p (fun i => E w ((P i).bad q R)) ≤ (∑ a,w a)*e := by
    unfold E
    simp only [mul_sum,sum_mul]
    rw [sum_comm]
    apply sum_le_sum
    intro a _
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h a) (hw a))
    rw [E,mul_sum]
    apply sum_congr rfl
    intros;ring
  have ex : ∃ i, 0 < p i := by
    by_contra! h0
    exact (by norm_num : ¬(1:ℝ) ≤ 0) (hp.2 ▸ sum_nonpos (s:=univ) fun i _ => h0 i)
  obtain ⟨i,hi⟩ := ex
  by_contra! bad
  refine (not_lt.mpr z) ?_
  nth_rw 1 [← E_const hp ((∑ a,w a)*e)]
  exact sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (bad (P j)).le (hp.1 j))
    ⟨i,mem_univ _,mul_lt_mul_of_pos_left (bad (P i)) hi⟩

theorem Can.bind (op : Can r q e R)
    (step : ∀ x,Can t q' e' (fun a y => R a x → S a y)) :
    Can (r+t) (q+q') (e+e') S := by
  intro w hw
  obtain ⟨P,hp⟩ := op w hw
  let w' (x : X) a := if P.out a = x then w a else 0
  choose F hf using fun x => step x (w' x) (fun a => ite_nonneg (hw a) le_rfl)
  refine ⟨P.bind F,?_⟩
  let W := univ.image P.out
  have mem a : P.out a ∈ W := mem_image_of_mem _ (mem_univ _)
  have mass : ∑ x ∈ W, ∑ a, w' x a = ∑ a,w a := by
    rw [sum_comm]
    simp only [w',sum_ite_eq,mem,if_true]
  have total := sum_le_sum (s:=W) (fun x _ => hf x)
  unfold E at *
  rw [← sum_mul,mass,sum_comm] at total
  rw [mul_add]
  apply le_trans _ (add_le_add hp total)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro a _
  simp only [w',ite_mul,zero_mul,sum_ite_eq,mem,if_true]
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hw a)
  simp only [Plan.bad,Plan.bind,splice_paid,Nat.cast_add]
  split <;> split <;> split <;> norm_num
  rename_i h h₁ h₂
  exact h ⟨add_le_add h₁.1 h₂.1,h₂.2 h₁.2⟩

#print axioms Can.random
#print axioms Can.bind
#print axioms Can.mono

end
end Review

