import R5Diverge

namespace RoundBudget
open Matched Real Finset Paper01 Paper01.FirstReadNormalForm Paper01.Adaptive
open scoped Classical
noncomputable section
variable {n R : ℕ} {s p q : ℝ}

variable {r z k t j : ℕ} {d : ℝ}
variable (C : Fin n → Fin r → Fin z) (I : Fin r → Fin n) (W : Fin r → Fin z)


variable [NeZero n] [NeZero z]
abbrev Trial (r n z : ℕ) := (Fin r → Fin n) × (Fin r → Fin z) × Bool

theorem units (f : (Fin r → Fin n) → ℝ) :
    (Fintype.card (Fin r → Fin n):ℝ) * (toss r n).E f = ∑ a, f a := by
  unfold toss Law.E
  rw [mul_sum]
  refine sum_congr rfl (fun a _ => ?_)
  simp [Law.joint,die,← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero r (show (n:ℝ)≠0 by exact_mod_cast NeZero.ne n))]

theorem trial_count (P : Trial r n z → Prop) [DecidablePred P] {b : ℝ}
    (h : avg (fun I W => flag (P (I,W,false)) + flag (P (I,W,true))) ≤ 2*b) :
    ((univ.filter P).card:ℝ) ≤ b * Fintype.card (Trial r n z) := by
  let x := (Fintype.card (Fin r → Fin n):ℝ)
  let y := (Fintype.card (Fin r → Fin z):ℝ)
  have k : ((univ.filter P).card:ℝ) = ∑ a, flag (P a) := by
    trans ∑ a ∈ univ.filter P, (1:ℝ)
    · simp
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases e : P i <;> simp [e]
  rw [k,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,add_comm (flag (P (_,_,true)))]
  have id : (Fintype.card (Trial r n z):ℝ) = x*(y*2) := by
    simp only [Trial,Fintype.card_prod,x,y,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  rw [id,show b*(x*(y*2)) = y*(x*(2*b)) by ring]
  have xx : 0≤x := Nat.cast_nonneg _
  have yy : 0≤y := Nat.cast_nonneg _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h xx) yy)
  unfold x y avg
  rw [units,mul_sum]
  simp only [units]
  exact le_rfl

#print axioms units
#print axioms trial_count

end
end RoundBudget

