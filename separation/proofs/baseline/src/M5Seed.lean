import M5Interface

namespace Review.Engine
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M K N T t b : ℕ} {s e q η : ℝ}

variable {H : ℝ} [NeZero n]

abbrev Tape (n T K : ℕ) := Fin (T+1) × (Fin T → Path n K)
def pad (x : Tape n T K) (j : ℕ) : Path n K :=
  if h : j<T then x.2 ⟨j,h⟩ else fun _ => (0,0)

theorem tape_card (n T K : ℕ) [NeZero n] :
    (Fintype.card (Tape n T K):ℝ) = (T+1:ℝ)*exp (T*K*(2*log n)) := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [mul_assoc,Real.exp_nat_mul,Real.exp_nat_mul,two_mul,exp_add,exp_log hn]
  simp [Tape,Path,Cell]

theorem repr_hot (A : Board n) (f : ℕ → Path n K) (ht : t ≤ T) :
    ∃ x : Tape n T K, hot t A f = hot x.1.val A (pad x) := by
  let x : Tape n T K := (⟨t,Nat.lt_succ_of_le ht⟩, fun j => f j)
  refine ⟨x,?_⟩
  have a (r s : ℕ) (h : s ≤ t) (i : Label n) :
      (∑ j ∈ Ico r s, dev A (f j) i) = ∑ j ∈ Ico r s, dev A (pad x j) i := by
    apply sum_congr rfl
    intro j hj
    have l := (mem_Ico.mp hj).2.trans_le (h.trans ht)
    simp [pad,l,x]
  change hot t A f = hot t A (pad x)
  ext i
  simp only [hot,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨r,s,g,b,c⟩
    exact ⟨r,s,g,b,c.trans_eq (a _ _ b i)⟩
  · rintro ⟨r,s,g,b,c⟩
    exact ⟨r,s,g,b,c.trans_eq (a _ _ b i).symm⟩

theorem miss_union {X : Type} [Fintype X] (U : X → Team n) :
    E (tuple m (lawLabel n)) (fun b => mark (∃ x, H < ((U x).card:ℝ) ∧
      ∀ j, b j ∉ U x)) ≤ (Fintype.card X:ℝ)*exp (-(m:ℝ)*(H/(2*n))) := by
  let p := tuple m (lawLabel n)
  have hp : Prob p := iid_prob probLabel m
  let fail := fun (b : Fin m → Label n) x =>
    H < ((U x).card:ℝ) ∧ ∀ t, b t ∉ U x
  have single (x : X) :
      E p (fun b => mark (fail b x)) ≤ exp (-(m:ℝ)*(H/(2*n))) := by
    by_cases z : H < ((U x).card:ℝ)
    · apply le_trans (E_mono hp (fun b => mark_mono (P:=fail b x) (fun l => l.2)))
      apply (missed (U x)).trans
      apply exp_monotone
      exact mul_le_mul_of_nonpos_left (div_le_div_of_nonneg_right z.le (by positivity)) (by simp)
    have he (b) : mark (fail b x) = 0 := by simp [mark,fail,z]
    simp only [he,E_const hp]
    exact (exp_pos _).le
  apply le_trans (b:=E p (fun b => ∑ x, mark (fail b x)))
  · exact E_mono hp fun b => mark_sum (F:=fail b) id
  rw [E_sum]
  apply le_trans (sum_le_sum (fun x _ => single x))
  rw [sum_const,card_univ,nsmul_eq_mul]

theorem seeding (h : (T+1:ℝ)*exp (T*K*(2*log n) - m*(H/(2*n))) ≤ e) :
    Seeding n T K m H e := by
  intro J
  let u (b : Fin m → Label n) := insert (true,(0:Fin n)) (insert (false,0) (univ.image b))
  apply Can.random _ (iid_prob (probLabel (n:=n)) m) (fun b => Plan.pure (u b))
  intro a
  let U (x : Tape n T K) := hot x.1.val (board a) (pad x)
  have y := miss_union (m:=m) (H:=H) U
  rw [tape_card,mul_assoc,← Real.exp_add,neg_mul,←sub_eq_add_neg] at y
  apply le_trans _ (y.trans h)
  apply E_mono (iid_prob probLabel m)
  intro b
  unfold Plan.bad
  split
  · exact mark_nn _
  · rename_i bad
    unfold mark
    rw [if_pos]
    by_contra no
    apply bad
    refine ⟨by simp [Plan.pure,paid],?_,?_,?_⟩
    · intro z;cases z <;> simp [Plan.pure,u]
    · have l : (univ.image b).card ≤ m := card_image_le.trans (by simp)
      change (u b).card ≤ _
      unfold u
      exact (card_insert_le ..).trans (Nat.add_le_add_right
        ((card_insert_le ..).trans (Nat.add_le_add_right l 1)) 1)
    · intro t ht f good
      obtain ⟨x,hx⟩ := repr_hot (board a) f ht
      by_contra! large
      apply no
      refine ⟨x,by unfold U;rw [← hx]; exact large,fun j hj => ?_⟩
      unfold U at hj
      rw [← hx] at hj
      obtain ⟨r,s,g,l,c⟩ := (mem_filter.mp hj).2
      have mem : b j ∈ u b := mem_insert_of_mem (mem_insert_of_mem
        (mem_image_of_mem _ (mem_univ _)))
      linarith [good _ mem r s g l]

#print axioms miss_union
#print axioms seeding
end
end Review.Engine
