import Q5Flow
import Q5Amplify

namespace Review
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M r t k K T : ℕ} {X Y I : Type} {q e q' e' c : ℝ}

open Review.Engine
variable {b L P d : ℝ}

namespace Channel
variable {N : ℕ} {H inc err : ℝ} {start : ℕ → ℝ} {R : ℕ → ℕ}
    (C : Channel n J T K N c H start inc err R)

variable [NeZero n]

def initial (u : Team n) : C.State 0 :=
  ⟨fun _ _ => (0,0),fun _ => 0,fun _ => 1,C.seed u⟩

omit [NeZero n] in
theorem loss_one (n : ℕ) : loss (fun _ : Label n => (1:ℝ)) = 2*n/n^4 := by
  simp [Engine.loss,Label]
omit [NeZero n] in
theorem healthy_one (hn : 2 ≤ n) : Healthy (fun _ : Label n => (1:ℝ)) := by
  refine ⟨fun _ => le_rfl,?_⟩
  rw [loss_one]
  have h : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have p : 0 < (n:ℝ) := by linarith
  rw [div_lt_one (by positivity)]
  have m := pow_le_pow_left₀ (by norm_num) h 3
  nlinarith only [mul_le_mul_of_nonneg_left m p.le,p]

theorem run (op : Staged n T K) (hJ : 0<J) (hc : 0≤c) (hi : 0 ≤ inc)
    (u : Team n) (base : ∀ b,(b,0)∈u) (ht : t≤T) :
    Quest (∑ j ∈ range t,(4096+R j))
      (fun a : Grid n J => C.worth u (board a) (C.initial u) 0 +
        t*extra n T K N c inc)
      (fun a (v : C.State t) i => C.worth u (board a) v i) := by
  induction t with
  | zero =>
    apply Quest.pure (C.initial u)
    intro a
    simp
  | succ t ih =>
    rw [sum_range_succ]
    let D := extra n T K N c inc
    have old : Quest (∑ j ∈ range t,(4096+R j))
        (fun a : Grid n J => C.worth u (board a) (C.initial u) 0 + ((t+1:ℕ):ℝ)*D)
        (fun a (v : C.State t) i => C.worth u (board a) v i+D) := by
      intro w hw
      obtain ⟨P,hp⟩ := ih (Nat.le_of_succ_le ht) w hw
      refine ⟨P,?_⟩
      simp only [Nat.cast_succ,add_mul,one_mul,←add_assoc]
      rw [E_add,E_add]
      exact add_le_add hp le_rfl
    apply old.bind
    intro x i
    apply (C.move1 op hJ hc hi ht u base x i).bind
    exact C.move2 op ht u x i

include C in
theorem finishRun (op : Staged n T K) (hn : 2≤n) (hJ : 0<J) (hc : 0≤c) (hi : 0 ≤ inc)
    (u : Team n) (base : ∀ b,(b,0)∈u) (nn : 0≤e') (budget : 1 ≤ c*q)
    (bound : start u.card + 2*n/n^4 + T*extra n T K N c inc ≤ e') :
    Can (∑ j ∈ range T,(4096+R j)) q e'
      (fun (a : Grid n J) v => Cover T K H (board a) u →
        |v-Paper01.Upper.IntervalSolver.gameValue (realGame (board a))| ≤ err) := by
  let S := fun a : Grid n J => Cover T K H (board a) u
  let out := fun x : C.State T => (∑ j ∈ range T,x.Z j)/T
  intro w hw
  let p a := if S a then w a else 0
  have pn (a) : 0 ≤ p a := ite_nonneg (hw a) le_rfl
  obtain ⟨P,hp⟩ := C.run op hJ hc hi u base le_rfl p pn
  let Q := (⟨P.ask,out ∘ P.out,P.step,fun a b h => congrArg out (P.obs a b h)⟩ :
    Plan n J (∑ j ∈ range T,(4096+R j)) ℝ)
  have init (a) (h : S a) : C.worth u (board a) (C.initial u) 0 ≤ start u.card+2*n/n^4 := by
    have ok : C.Valid u (board a) (C.initial u) := by
      have hw := healthy_one hn
      refine ⟨⟨h,hw,fun _ lt => (Nat.not_lt_zero _ lt).elim,?_,?_⟩,?_⟩
      · intro i _ r hr
        have rz := Nat.eq_zero_of_le_zero hr
        simpa [initial,tally,rz] using (op.1 0 (Nat.zero_le _) _ hw i).1
      · intro i _ r j hr hj
        have rz := Nat.eq_zero_of_le_zero (hr.trans hj)
        have jz := Nat.eq_zero_of_le_zero hj
        norm_num [tally,rz,jz]
      simp only [initial,C.first,subset_rfl]
    rw [worth,if_pos ok]
    apply (min_le_right _ _).trans
    simp only [initial,Nat.cast_zero,mul_zero,add_zero,loss_one]
    exact add_le_add (C.start _ u _) le_rfl
  have hq : 0≤q := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ c*q)
    (lt_of_le_of_ne hc (by intro z;rw [←z,zero_mul] at budget;linarith))
  have qp (a) : (paid (Q.clip q 0).ask a (∑ j ∈ range T,(4096+R j)):ℝ) ≤ q :=
    (Q.clip_cap q hq a _).1
  refine ⟨Q.clip q 0,le_trans ?_ (hp.trans ?_)⟩
  · apply sum_le_sum
    intro a _
    by_cases h : S a
    · simp only [p,if_pos h]
      apply mul_le_mul_of_nonneg_left _ (hw a)
      let x := P.out a
      let j := paid P.ask a (∑ j ∈ range T,(4096+R j))
      change (Q.clip q 0).bad _ _ a ≤ C.worth u (board a) x j
      rw [worth]
      unfold Plan.bad
      by_cases v : C.Valid u (board a) x
      · rw [if_pos v]
        have y := C.floor le_rfl _ _ _ x.data v.1.weight (v.1.few le_rfl)
        have l := healthy_nn v.1.weight
        split
        · exact le_min zero_le_one (by have := y.1;positivity)
        rename_i miss
        refine le_min le_rfl (le_of_not_gt fun small => ?_)
        have fit : (j:ℝ) ≤ q := by
          by_contra! many
          linarith only [l,y.1,small,mul_le_mul_of_nonneg_left many.le hc,budget]
        refine miss ⟨qp a,fun _ => ?_⟩
        change |(if (j:ℝ) ≤ q then out x else 0)-_| ≤ _
        rw [if_pos fit]
        exact C.finish _ _ _ _ x.data v.1.weight (v.1.few le_rfl) v.1.pay
          (by linarith only [small,l,show 0 ≤ c*j by positivity])
      rw [if_neg v]
      split <;> norm_num
    have y : ¬Cover T K H (board a) u := h
    simp [p,h,Plan.bad,y,qp]
  rw [sum_mul]
  apply sum_le_sum
  intro a _
  by_cases h : S a
  · simp only [p,if_pos h]
    exact mul_le_mul_of_nonneg_left (by linarith [init a h]) (hw a)
  simp only [p,if_neg h,zero_mul]
  exact mul_nonneg (hw a) nn

include C in
theorem solve (op : Staged n T K) (hn : 2≤n) (hJ : 0<J) (hc : 0≤c) (hi : 0 ≤ inc)
    (seed : Seeding n T K m H e) (nn : e≤e') (budget : 1 ≤ c*q)
    (bound : ∀ a : ℕ, a≤m+2 → start a + 2*n/n^4 + T*extra n T K N c inc ≤ e'-e) :
    Can (∑ j ∈ range T,(4096+R j)) q e' (fun (a : Grid n J) v =>
      |v-Paper01.Upper.IntervalSolver.gameValue (realGame (board a))| ≤ err) := by
  rw [←Nat.zero_add (∑ j ∈ range T,(4096+R j)),←zero_add q,
    show e'=e+(e'-e) by ring]
  apply (seed J).bind
  intro u
  by_cases y : (∀ b,(b,0)∈u) ∧ u.card≤m+2
  · apply (C.finishRun op hn hJ hc hi u y.1 (sub_nonneg.mpr nn) budget
      (bound _ y.2)).mono le_rfl le_rfl
    exact fun _ _ h x => h x.2.2
  have hq : 0≤q := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ c*q)
    (lt_of_le_of_ne hc (by intro z;rw [←z,zero_mul] at budget;linarith))
  apply Can.trivial 0 hq (sub_nonneg.mpr nn)
  intro a z
  exact (y ⟨z.1,z.2.1⟩).elim

#print axioms solve
#print axioms run
#print axioms finishRun
end Channel
end
end Review

