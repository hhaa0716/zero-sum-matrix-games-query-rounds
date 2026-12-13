import Q5Action

namespace Review
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M r t k : ℕ} {X Y I : Type} {q e q' e' : ℝ}

variable {R : Grid n J → X → Prop}
namespace Plan
variable (P : Plan n J r X) (L : ℝ)
def stopAsk : Requests n J := fun a i =>
  if (paid P.ask a (i+1):ℝ) ≤ L then P.ask a i else ∅

theorem stopEq {a b : Grid n J} {k : ℕ} (hk : k ≤ r)
    (h : agree (P.stopAsk L) a b k) :
    (paid P.ask a k = paid P.ask b k ∧ agree P.ask a b k) ∨
    (L < (paid P.ask a k:ℝ) ∧ L < (paid P.ask b k:ℝ)) := by
  induction k with
  | zero => exact Or.inl ⟨rfl,fun _ e => False.elim (Nat.not_lt_zero _ e)⟩
  | succ t ih =>
    obtain ⟨eq,past⟩|⟨oa,ob⟩ := ih (Nat.le_of_succ_le hk)
      (fun i hi => h i (Nat.lt_succ_of_lt hi))
    · have next := P.step t hk a b past
      have same : paid P.ask a (t+1) = paid P.ask b (t+1) := by
        rw [paid_next,paid_next,eq,next]
      by_cases ok : (paid P.ask a (t+1):ℝ) ≤ L
      · refine Or.inl ⟨same,?_⟩
        intro j hj i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with old|he
        · exact past _ old _ hi
        subst j
        apply h _ (Nat.lt_succ_self _)
        rwa [stopAsk,if_pos ok]
      · exact Or.inr ⟨lt_of_not_ge ok,by rw [←same];exact lt_of_not_ge ok⟩
    · right
      exact ⟨lt_of_lt_of_le oa (Nat.cast_le.mpr (by rw [paid_next];omega)),
        lt_of_lt_of_le ob (Nat.cast_le.mpr (by rw [paid_next];omega))⟩

def clip (x : X) : Plan n J r X where
  ask := P.stopAsk L
  out := fun a => if (paid P.ask a r:ℝ) ≤ L then P.out a else x
  step := by
    intro t ht a b h
    obtain ⟨eq,past⟩|⟨oa,ob⟩ := P.stopEq L ht.le h
    · have next := P.step t ht _ _ past
      unfold stopAsk
      rw [paid_next,paid_next,eq,next]
    · have la : L < (paid P.ask a (t+1):ℝ) :=
        oa.trans_le (Nat.cast_le.mpr (by rw [paid_next];omega))
      have lb : L < (paid P.ask b (t+1):ℝ) :=
        ob.trans_le (Nat.cast_le.mpr (by rw [paid_next];omega))
      unfold stopAsk;rw [if_neg la.not_ge,if_neg lb.not_ge]
  obs := by
    intro a b h
    obtain ⟨eq,past⟩|⟨oa,ob⟩ := P.stopEq L le_rfl h
    · rw [eq,P.obs _ _ past]
    · rw [if_neg oa.not_ge,if_neg ob.not_ge]

theorem clip_cap (hL : 0 ≤ L) (a : Grid n J) (k : ℕ) :
    (paid (P.stopAsk L) a k:ℝ) ≤ L ∧ paid (P.stopAsk L) a k ≤ paid P.ask a k := by
  induction k with
  | zero => simp [paid,hL]
  | succ k ih =>
    rw [paid_next]
    by_cases ok : (paid P.ask a (k+1):ℝ) ≤ L
    · rw [stopAsk,if_pos ok]
      have e : paid (P.stopAsk L) a k + (P.ask a k).card ≤ paid P.ask a (k+1) := by
        rw [paid_next]
        exact Nat.add_le_add_right ih.2 _
      exact ⟨(Nat.cast_le.mpr e).trans ok,e⟩
    · rw [stopAsk,if_neg ok,card_empty,add_zero,paid_next]
      exact ⟨ih.1,ih.2.trans (Nat.le_add_right _ _)⟩
end Plan

/-- A check is a single deterministic extra batch whose value certifies success. -/
theorem Can.boost (op : Can r q e R) (next : Can t q' e' R) (hq : 0 ≤ q) (hq' : 0 ≤ q') (he' : 0 ≤ e')
    (check : X → Finset (Cell n)) {v : ℝ} (hv : ∀ x, ((check x).card:ℝ) ≤ v)
    (ok : ∀ x a b, (∀ i ∈ check x,board a i = board b i) → (R a x ↔ R b x)) :
    Can (r+(1+t)) (q+(v+q')) (e*e') R := by
  intro w hw
  obtain ⟨P,hp⟩ := op w hw
  obtain ⟨U,hu⟩ := next (fun a => w a*P.bad q R a)
    (fun a => mul_nonneg (hw a) (by unfold Plan.bad;split <;> norm_num))
  let P' := P.clip q (P.out (Classical.arbitrary _))
  let test := fun x => Plan.one (check x) (fun a => decide (R a x))
    (fun a b h => decide_eq_decide.mpr (ok x a b h))
  let F (x : X) (b : Bool) := if b then
    (⟨fun _ _ => ∅,fun _ => x,fun _ _ _ _ _ => rfl,fun _ _ _ => rfl⟩ : Plan n J t X) else U
  let W := P'.bind (fun x => (test x).bind (F x))
  refine ⟨W,?_⟩
  rw [← mul_assoc]
  apply le_trans _ (hu.trans (mul_le_mul_of_nonneg_right hp he'))
  apply sum_le_sum
  intro a _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hw a)
  let x := P'.out a
  have fst : (paid P'.ask a r:ℝ) ≤ q := (P.clip_cap q hq a r).1
  have snd : (paid (test x).ask a 1:ℝ) ≤ v := by simpa [paid,Plan.one,test] using hv x
  have cond : R a x ∨ P.bad q R a = 1 := by
    unfold Plan.bad
    split
    · rename_i h
      left
      simp only [x,P',Plan.clip,if_pos h.1]
      exact h.2
    · exact Or.inr rfl
  have nonneg : 0 ≤ P.bad q R a * U.bad q' R a := by
    unfold Plan.bad; split <;> split <;> norm_num
  by_cases hx : R a x
  · apply le_trans _ nonneg
    apply le_of_eq
    rw [Plan.bad,if_pos]
    rw [show paid W.ask a (r+(1+t)) = paid P'.ask a r +
         (paid (test x).ask a 1 + paid (F x (decide (R a x))).ask a t) by
        exact (splice_paid P'.ask (fun b => ((test (P'.out b)).bind (F (P'.out b))).ask b) a r (1+t)).trans
          (congrArg (paid P'.ask a r + ·) (splice_paid (test x).ask
            (fun b => (F x ((test x).out b)).ask b) a 1 t)),Nat.cast_add,Nat.cast_add]
    change _ + (_ + (paid (F x (decide (R a x))).ask a t:ℝ)) ≤ _ ∧
      R a ((F x (decide (R a x))).out a)
    simp only [hx,decide_true,F,if_true]
    simpa only [paid,card_empty,sum_const_zero,Nat.cast_zero] using
      And.intro (add_le_add fst (add_le_add snd hq')) True.intro
  rw [cond.resolve_left hx,one_mul]
  unfold Plan.bad
  split <;> split <;> norm_num
  rename_i h h'
  apply h
  rw [show paid W.ask a (r+(1+t)) = paid P'.ask a r +
         (paid (test x).ask a 1 + paid (F x (decide (R a x))).ask a t) by
        exact (splice_paid P'.ask (fun b => ((test (P'.out b)).bind (F (P'.out b))).ask b) a r (1+t)).trans
          (congrArg (paid P'.ask a r + ·) (splice_paid (test x).ask
            (fun b => (F x ((test x).out b)).ask b) a 1 t)),Nat.cast_add,Nat.cast_add]
  change _ + (_ + (paid (F x (decide (R a x))).ask a t:ℝ)) ≤ _ ∧
    R a ((F x (decide (R a x))).out a)
  simp only [hx,decide_false,F,Bool.false_eq_true,if_false]
  exact ⟨add_le_add fst (add_le_add snd h'.1),h'.2⟩


theorem Can.repeatCheck (op : Can r q e R) (hq : 0 ≤ q) (he : 0 ≤ e)
    (check : X → Finset (Cell n)) {v : ℝ} (hv : ∀ x, ((check x).card:ℝ) ≤ v)
    (ok : ∀ x a b, (∀ i ∈ check x,board a i = board b i) → (R a x ↔ R b x))
    (k : ℕ) (x₀ : X) :
    Can (k*(r+1)) (k*(q+v)) (e^k) R := by
  induction k with
  | zero =>
    intro w hw
    rw [Nat.zero_mul]
    refine ⟨Plan.pure x₀,?_⟩
    rw [pow_zero,sum_mul]
    apply sum_le_sum
    exact fun a _ => mul_le_mul_of_nonneg_left (by unfold Plan.bad; split <;> norm_num) (hw a)
  | succ k ih =>
    have vp := (Nat.cast_nonneg _).trans (hv x₀)
    have y := op.boost ih hq (by positivity) (by positivity) check hv ok
    rw [pow_succ',Nat.succ_mul,add_comm,add_assoc]
    push_cast
    rw [show ((k:ℝ)+1)*(q+v) = q+(v+k*(q+v)) by ring]
    exact y

#print axioms Can.repeatCheck
#print axioms Can.boost
end
end Review

