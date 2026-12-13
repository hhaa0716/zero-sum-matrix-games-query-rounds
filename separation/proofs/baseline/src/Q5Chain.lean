import Q5Risk
import R5Log

namespace Review
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M r t k : ℕ} {X Y I : Type} {q e q' e' : ℝ}

open RoundBudget
variable {d b H L : ℝ}
theorem shrink_pos (b : ℝ) : 0 < shrink b := exp_pos _
theorem shrink_anti {u v : ℝ} (h : u ≤ v) : shrink v ≤ shrink u := by
  apply exp_monotone;linarith
theorem rate_pos (d : ℝ) : 0 < rate d := by unfold rate;positivity
theorem fast (b : ℝ) :
    2*exp (-exp b) ≤ exp (-b) ∧ 2*shrink (exp b) ≤ shrink b := by
  have f : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  constructor
  · apply le_trans (mul_le_mul_of_nonneg_right f (exp_pos _).le)
    rw [←exp_add,exp_le_exp]
    linarith [add_one_le_exp b]
  apply le_trans (mul_le_mul_of_nonneg_right f (shrink_pos _).le)
  rw [shrink,shrink,←exp_add,exp_le_exp]
  linarith [add_one_le_exp b]

theorem next_cost (n : ℕ) (d b : ℝ) {v : Finset (Label n)}
    (h : (v.card:ℝ) ≤ 2*n*shrink b) :
    rate d*exp b*v.card + 4*rate d*n*exp (-exp b) ≤ 4*rate d*n*exp (-b) := by
  have dp := rate_pos d
  have u := mul_le_mul_of_nonneg_left h (show 0≤rate d*exp b by positivity)
  have eq : rate d*exp b*(2*n*shrink b) = 2*rate d*n*exp (-b) := by
    rw [show rate d*exp b*(2*n*shrink b) = 2*rate d*n*(exp b*shrink b) by ring,
      shrink,←exp_add,show b + -2*b = -b by ring]
  rw [eq] at u
  linarith only [u,mul_le_mul_of_nonneg_left (fast b).1 (show 0 ≤ rate d*n by positivity)]

def pending (A : Board n) (f : Path n M) (μ : Label n → ℝ) (u v : Finset (Label n))
    (d L b : ℝ) :=
  (v.card:ℝ) ≤ 2*n*shrink L ∧ weight μ (miss A f u v d) ≤ 2*shrink b

theorem trans_miss (A : Board n) (f : Path n M) (u v w : Finset (Label n)) (d : ℝ) :
    miss A f u w d ⊆ miss A f u v d ∪ miss A f v w d := by
  intro i hi
  obtain ⟨h,g⟩ := mem_sdiff.mp hi
  by_cases y : i ∈ v
  · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp h).1,y⟩,g⟩)
  exact mem_union_left _ (mem_sdiff.mpr ⟨h,y⟩)

theorem chain [NeZero n] (hd : 0<d) (hb : 1≤b) (hM : 0<M) (hJ : 0<J)
    (hH : H ≤ n*shrink L) (f : Path n M) (u : Finset (Label n)) (z : ℝ)
    (μ : Grid n J → Label n → ℝ) (hm : ∀ x,light (μ x)) (k : ℕ)
    (steps : RoundBudget.star L < RoundBudget.star b + k) :
    Can (1+k) (rate d*b*u.card + 4*rate d*n*exp (-b)) (8*shrink b)
      (fun (x : Grid n J) v => center (board x) f = z →
        ((exc d (board x) f).card:ℝ) ≤ H → pending (board x) f (μ x) u v d L b) := by
  induction k generalizing b u with
  | zero =>
    have hL : L ≤ b := le_of_not_gt (fun y => (star_mono y.le).not_gt steps)
    have dp := rate_pos d
    apply (screen hd hb hM hJ f u z H μ hm).mono (le_add_of_nonneg_right (by positivity))
      (by linarith [shrink_pos b])
    intro x v hv eq sm
    obtain ⟨y,g⟩ := hv eq sm
    exact ⟨by linarith [mul_le_mul_of_nonneg_left (shrink_anti hL) (Nat.cast_nonneg n)],
      by linarith [shrink_pos b]⟩
  | succ k ih =>
    by_cases stop : L ≤ b
    · have dp := rate_pos d
      apply ((screen hd hb hM hJ f u z H μ hm).pad (Nat.le_add_right _ _)).mono
        (le_add_of_nonneg_right (by positivity)) (by linarith [shrink_pos b])
      intro x v hv eq sm
      obtain ⟨y,g⟩ := hv eq sm
      exact ⟨by linarith [mul_le_mul_of_nonneg_left (shrink_anti stop) (Nat.cast_nonneg n)],
        by linarith [shrink_pos b]⟩
    have b' : 1 ≤ exp b := by linarith [add_one_le_exp b]
    have steps' : RoundBudget.star L < RoundBudget.star (exp b) + k := by rw [star_exp hb];omega
    rw [show 1+k.succ = 1+(1+k) by omega,
      show 8*shrink b = 4*shrink b + 4*shrink b by ring]
    apply (screen hd hb hM hJ f u z H μ hm).bind
    intro v
    by_cases small : (v.card:ℝ) ≤ 2*n*shrink b
    · apply (ih b' v steps').mono (next_cost n d b small) (by linarith [(fast b).2])
      intro x w hw hv eq sm
      obtain ⟨_,m⟩ := hv eq sm
      obtain ⟨p,y⟩ := hw eq sm
      refine ⟨p,?_⟩
      apply (weight_le (hm x) (trans_miss (board x) f u v w d)).trans
      apply (weight_join (hm x) _ _).trans
      linarith [(fast b).2]
    have dp := rate_pos d
    apply Can.trivial ∅ (by positivity) (by have := shrink_pos b;positivity)
    intro x hv eq sm
    have val := (hv eq sm).1
    have hl := mul_le_mul_of_nonneg_left (shrink_anti (le_of_not_ge stop)) (Nat.cast_nonneg n)
    exact (small (by linarith)).elim

#print axioms chain
end
end Review

