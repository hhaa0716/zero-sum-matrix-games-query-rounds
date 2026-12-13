import M5Asymptotic

namespace Review.Engine.Paired
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M K N T t b : ℕ} {s e q η H : ℝ}


def pairProb (n : ℕ) (z : Cell n) := uniform n z.1 * uniform n z.2

def team (f : Path n m) : Team n :=
  (univ.image (fun j => (true,(f j).1))) ∪ (univ.image (fun j => (false,(f j).2)))

def guarded (u : Team n) := ∀ b, ∃ i, (b,i) ∈ u

theorem card (f : Path n m) : (team f).card ≤ 2*m := by
  unfold team
  refine (card_union_le ..).trans ?_
  rw [two_mul]
  exact Nat.add_le_add (card_image_le.trans (by simp)) (card_image_le.trans (by simp))

theorem retained (hm : 0 < m) (f : Path n m) : guarded (team f) := by
  let j : Fin m := ⟨0,hm⟩
  intro b
  cases b
  · exact ⟨(f j).2,mem_union_right _ (mem_image_of_mem _ (mem_univ j))⟩
  · exact ⟨(f j).1,mem_union_left _ (mem_image_of_mem _ (mem_univ j))⟩

variable [NeZero n]

theorem prob : Prob (pairProb n) := by
  have h := uniform_prob (NeZero.pos n)
  refine ⟨fun _ => mul_nonneg (h.1 _) (h.1 _),?_⟩
  rw [Fintype.sum_prod_type]
  simp only [pairProb,←mul_sum,h.2,mul_one]

def missed (u : Team n) (c : Cell n) := (true,c.1) ∉ u ∧ (false,c.2) ∉ u

theorem once (u : Team n) :
    (∑ z : Cell n, if missed u z then pairProb n z else 0) ≤ 1-u.card/(2*(n:ℝ)) := by
  let g (b : Bool) (i : Fin n) := if (b,i) ∈ u then (0:ℝ) else lawLabel n (b,i)
  have b (z : Cell n) : (if missed u z then pairProb n z else 0) ≤
      g true z.1 * uniform n z.2 + uniform n z.1 * g false z.2 := by
    split
    next h =>
      simp only [g,if_neg h.1,if_neg h.2,pairProb,uniform,lawLabel]
      rw [mul_inv_rev];exact le_of_eq (by ring)
    next =>
      have hn := uniform_prob (NeZero.pos n)
      have p (k : Bool) (i : Fin n) : 0 ≤ g k i := by unfold g;split;exact le_rfl;exact probLabel.1 _
      exact add_nonneg (mul_nonneg (p _ _) (hn.1 _)) (mul_nonneg (hn.1 _) (p _ _))
  apply (sum_le_sum (fun z _ => b z)).trans_eq
  rw [← unseen_one u,Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_bool]
  have h := uniform_prob (NeZero.pos n)
  simp only [sum_add_distrib,←mul_sum,←sum_mul,h.2,mul_one,one_mul]
  rfl

theorem avoid (u : Team n) :
    E (tuple m (pairProb n)) (fun f => mark (∀ j, missed u (f j))) ≤
      exp (-(m:ℝ) * (u.card/(2*(n:ℝ)))) := by
  let g (z : Cell n) := if missed u z then pairProb n z else 0
  have nn (z : Cell n) : 0 ≤ g z := ite_nonneg (prob.1 z) le_rfl
  calc
    _ ≤ ∑ f : Path n m, ∏ j, g (f j) := by
      apply sum_le_sum
      intro f _
      dsimp only [mark]
      split
      · rename_i hit
        rw [mul_one]
        exact le_of_eq (prod_congr rfl (fun j _ => (if_pos (hit j)).symm))
      · rw [mul_zero]
        exact prod_nonneg (fun j _ => nn _)
    _ = (∑ z, g z)^m := by
      rw [← Fintype.prod_sum (fun _ : Fin m => g)]
      simp only [prod_const,card_univ,Fintype.card_fin]
    _ ≤ _ := by
      have b : ∑ z, g z ≤ exp (-(u.card/(2*(n:ℝ)))) :=
        (once u).trans (by linarith [Real.add_one_le_exp (-(u.card/(2*(n:ℝ))) )])
      have l := pow_le_pow_left₀ (sum_nonneg (fun z _ => nn z)) b m
      rwa [← Real.exp_nat_mul,mul_neg,←neg_mul] at l

theorem many {X : Type} [Fintype X] (U : X → Team n) :
    E (tuple m (pairProb n)) (fun f => mark (∃ x, H < ((U x).card:ℝ) ∧
      ∀ j, missed (U x) (f j))) ≤ (Fintype.card X:ℝ)*exp (-(m:ℝ)*(H/(2*n))) := by
  let p := tuple m (pairProb n)
  have hp : Prob p := iid_prob prob m
  let fail := fun (f : Path n m) x => H < ((U x).card:ℝ) ∧ ∀ j, missed (U x) (f j)
  have single (x : X) :
      E p (fun f => mark (fail f x)) ≤ exp (-(m:ℝ)*(H/(2*n))) := by
    by_cases z : H < ((U x).card:ℝ)
    · apply le_trans (E_mono hp (fun f => mark_mono (P:=fail f x) (fun l => l.2)))
      apply (avoid (U x)).trans
      apply exp_monotone
      exact mul_le_mul_of_nonpos_left (div_le_div_of_nonneg_right z.le (by positivity)) (by simp)
    have he (f) : mark (fail f x) = 0 := by simp [mark,fail,z]
    simp only [he,E_const hp]
    exact (exp_pos _).le
  apply le_trans (b:=E p (fun f => ∑ x, mark (fail f x)))
  · exact E_mono hp fun f => mark_sum (F:=fail f) id
  rw [E_sum]
  apply le_trans (sum_le_sum (fun x _ => single x))
  rw [sum_const,card_univ,nsmul_eq_mul]

theorem cover (A : Board n) :
    E (tuple m (pairProb n)) (fun f => mark (¬ Cover T K H A (team f))) ≤
      (T+1:ℝ)*exp (T*K*(2*log n)-m*(H/(2*n))) := by
  let U (x : Tape n T K) := hot x.1.val A (pad x)
  have y := many (m:=m) (H:=H) U
  rw [tape_card,mul_assoc,← Real.exp_add,neg_mul,←sub_eq_add_neg] at y
  apply le_trans _ y
  apply E_mono (iid_prob prob m)
  intro b
  apply mark_mono
  unfold Cover
  push Not
  rintro ⟨t,ht,f,good,large⟩
  obtain ⟨x,hx⟩ := repr_hot A f ht
  have ex (i : Label n) (hi : i ∈ team b) : i ∉ U x := by
    intro p
    unfold U at p
    rw [← hx] at p
    obtain ⟨r,s,g,l,c⟩ := (mem_filter.mp p).2
    linarith [good _ hi r s g l]
  exact ⟨x,by unfold U;rw [←hx];exact large,fun j =>
    ⟨ex _ (mem_union_left _ (mem_image_of_mem _ (mem_univ j))),
     ex _ (mem_union_right _ (mem_image_of_mem _ (mem_univ j)))⟩⟩

#print axioms cover
end
end Review.Engine.Paired