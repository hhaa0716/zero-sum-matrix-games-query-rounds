import Z3Facts
import S3Decode

namespace Thin
open Batch2 Real BinaryReduction.FrontTwoBatch Finset
open scoped Classical
noncomputable section
variable {n M : ℕ} [NeZero n] {s : ℝ} (P : Param n M s)

open Paper01.Upper.IntervalSolver

omit [NeZero n] in
theorem scale_margin : (M:ℝ)^6*mult P M + 1 ≤ exp (P.l*P.H) := by
  have m := P.m
  have m1 : 1 ≤ (M:ℝ) := by linarith
  have hm : 1 ≤ (M:ℝ)^6 := one_le_pow₀ m1
  have u := mult_one P M
  apply le_trans _ P.error
  change _ ≤ (M:ℝ)^8*mult P M
  have y : (2:ℝ)*(M:ℝ)^6 ≤ (M:ℝ)^8 := by
    rw [show 8=2+6 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  linarith [mul_le_mul_of_nonneg_right y (by linarith : 0≤mult P M),
    one_le_mul_of_one_le_of_one_le hm u]

variable {P} {J t : ℕ} {x : Match P} {a : Grid n J}

theorem Reach.totals (r : Reach P (board a) M x) (h : 0<J) (b : raw P M x < 1)
    (i : Label n) : (x.X i).total ≤ 6*P.H+4 := by
  have hd : (x.X i).d ≤ P.H := by
    apply le_of_mul_le_mul_left _ P.ld
    apply exp_le_exp.mp
    have e : exp (P.l*(x.X i).d)-1 ≤ neg P x := by
      exact single_le_sum (fun j _ => sub_nonneg.mpr
        (one_le_exp_iff.mpr (mul_nonneg P.ld.le (d_nonneg (r.valid h j))))) (mem_univ i)
    linarith only [e,scale_margin P,(r.pieces h le_rfl b).2.2.1]
  exact gain_bound (r.valid h i) P.hp P.pu P.he P.eu P.hh P.can hd (r.slight h le_rfl b i)

theorem Reach.paid {A : Board n} (r : Reach P A t x) :
    x.v = ∑ j ∈ range t, play A (x.f j) := by
  induction r with
  | start => simp [beginGame]
  | @move t x ok d ih =>
    rw [sum_range_succ]
    simp only [next,ok.time,Function.update_self,ih]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (ne_of_lt (mem_range.mp hj))]

theorem Reach.terminal (r : Reach P (board a) M x) (h : 0<J) :
    0 ≤ credit P (board a) M x ∧ (credit P (board a) M x < 1 →
    (x.cost:ℝ) ≤ charge P ∧ sound (realGame (board a)) (decode P x.f x.v) ∧
      width (decode P x.f x.v) ≤ s/2) := by
  unfold credit
  split
  · constructor
    · obtain ⟨w,d⟩ := r.positives h
      have e := epos P x
      have q := P.cp
      have m := P.mp
      have l := P.lp
      have g := mult_pos P M
      unfold raw
      rw [sub_self,zero_div,add_zero]
      positivity
    intro b
    refine ⟨(r.pieces h le_rfl b).2.2.2,decode_ok P x.f x.v (board a) ?_ ?_⟩
    · intro i
      have hi := r.totals h b (true,i)
      rw [r.total] at hi
      rw [r.paid,←sum_sub_distrib]
      exact hi
    · intro j
      have hj := r.totals h b (false,j)
      rw [r.total] at hj
      rw [r.paid,←sum_sub_distrib]
      exact hj
  exact ⟨zero_le_one,fun b => ((lt_irrefl _) b).elim⟩

#print axioms Reach.terminal
#print axioms Reach.totals
end
end Thin

