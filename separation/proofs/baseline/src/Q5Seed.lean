import Q5Path
import S3SeedBounds

namespace Review
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M r t k : ℕ} {X Y I : Type} {q e q' e' : ℝ}

variable {d H : ℝ}
def exc (d : ℝ) (A : Board n) (f : Path n M) :=
  univ.filter fun i => d < dev A f i
def covers (M : ℕ) (d H : ℝ) (A : Board n) (u : Finset (Label n)) :=
  ∀ f : Path n M, (∀ i ∈ u, dev A f i ≤ d) → ((exc d A f).card:ℝ) ≤ H

def mark (P : Prop) : ℝ := if P then 1 else 0
theorem mark_nn (P : Prop) : 0 ≤ mark P := by unfold mark; split <;> norm_num
theorem mark_mono {P Q : Prop} (h : P → Q) : mark P ≤ mark Q := by
  unfold mark;split <;> split <;> norm_num
  exact absurd (h (by assumption)) (by assumption)
theorem mark_sum [Fintype X] {P : Prop} {F : X → Prop} (h : P → ∃ i,F i) :
    mark P ≤ ∑ i,mark (F i) := by
  by_cases hp : P
  · obtain ⟨i,e⟩ := h hp
    exact (mark_mono (fun _ => e)).trans (single_le_sum (f:=fun x => mark (F x))
      (fun x _ => mark_nn _) (mem_univ i))
  simp [mark,hp]


theorem missed [NeZero n] (u : Finset (Label n)) :
    E (tuple k (lawLabel n)) (fun f => mark (∀ i, f i ∉ u)) ≤
      exp (-(k:ℝ) * (u.card/(2*(n:ℝ)))) := by
  let m := fun i => if i ∈ u then (0:ℝ) else lawLabel n i
  have nn (i : Label n) : 0 ≤ m i := ite_nonneg le_rfl (probLabel.1 i)
  have single : ∑ i,m i = 1-u.card/(2*(n:ℝ)) := unseen_one u
  calc
    _ ≤ ∑ f : Fin k → Label n, ∏ t, m (f t) := by
      apply sum_le_sum
      intro f _
      dsimp only [mark]
      split
      · rename_i ne
        rw [mul_one]
        unfold tuple
        apply le_of_eq
        apply prod_congr rfl
        intro t _
        exact (if_neg (ne t)).symm
      · rw [mul_zero]
        exact prod_nonneg (fun t _ => nn _)
    _ = (1-u.card/(2*(n:ℝ))) ^ k := by
      rw [← Fintype.prod_sum (fun _ : Fin k => m)]
      simp only [single,prod_const,card_univ,Fintype.card_fin]
    _ ≤ _ := by
      have low : 0 ≤ 1-u.card/(2*(n:ℝ)) := single ▸ sum_nonneg (fun i _ => nn i)
      have le := pow_le_pow_left₀ low
        (show 1-u.card/(2*(n:ℝ)) ≤ exp (-(u.card/(2*(n:ℝ)))) by
          linarith [Real.add_one_le_exp (-(u.card/(2*(n:ℝ))))]) k
      rwa [← Real.exp_nat_mul,mul_neg,← neg_mul] at le

theorem seed [NeZero n] (d : ℝ)
    (h : exp ((M:ℝ)*(2*log n)-k*(H/(2*n))) ≤ e) :
    Can 0 0 e (fun (a : Grid n J) (u : Finset (Label n)) =>
      u.card ≤ k ∧ covers M d H (board a) u) := by
  let p := tuple k (lawLabel n)
  have hp : Prob p := iid_prob probLabel k
  apply Can.random p hp (fun b => Plan.pure (univ.image b))
  intro a
  let U := fun f : Path n M => exc d (board a) f
  let fail := fun (b : Fin k → Label n) f =>
    H < ((U f).card:ℝ) ∧ ∀ t, b t ∉ U f
  have single (f : Path n M) :
      E p (fun b => mark (fail b f)) ≤ exp (-(k:ℝ)*(H/(2*n))) := by
    by_cases z : H < ((U f).card:ℝ)
    · apply le_trans (E_mono hp (fun b => mark_mono (P:=fail b f) (fun l => l.2)))
      apply (missed (U f)).trans
      apply exp_monotone
      exact mul_le_mul_of_nonpos_left (div_le_div_of_nonneg_right z.le (by positivity))
        (by simp)
    have he (b) : mark (fail b f) = 0 := by simp [mark,fail,z]
    simp only [he,E_const hp]
    exact (exp_pos _).le
  apply le_trans (b:=E p (fun b => ∑ f, mark (fail b f)))
  · apply E_mono hp
    intro b
    have small : (univ.image b).card ≤ k := card_image_le.trans (by simp)
    by_cases hh : covers M d H (board a) (univ.image b)
    · have v : 0 ≤ ∑ f, mark (fail b f) := sum_nonneg fun _ _ => mark_nn _
      simpa [Plan.bad,Plan.pure,paid,small,hh] using v
    simpa only [Plan.bad,Plan.pure,paid,sum_range_zero,Nat.cast_zero,le_refl,small,hh,
      and_false,if_false,mark,not_false_eq_true,if_true] using
      (mark_sum (P:=¬covers M d H (board a) (univ.image b)) (F:=fail b) (by
        intro hf
        unfold covers at hf
        push Not at hf
        obtain ⟨f,hf,lg⟩ := hf
        refine ⟨f,lg,fun i hi => ?_⟩
        exact (hf _ (mem_image_of_mem b (mem_univ i))).not_gt (mem_filter.mp hi).2))
  rw [E_sum]
  apply le_trans (sum_le_sum (fun f _ => single f))
  rw [sum_const,card_univ,nsmul_eq_mul]
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have card : (Fintype.card (Path n M):ℝ) = exp ((M:ℝ)*(2*log n)) := by
    rw [Real.exp_nat_mul,two_mul,exp_add,exp_log hn]
    simp [Path,Cell]
  rw [card,← exp_add,neg_mul,←sub_eq_add_neg]
  exact h

#print axioms seed
end
end Review

