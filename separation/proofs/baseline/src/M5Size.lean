import M5Stage
import V2Scale

namespace Review.Engine
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M K N T t b : ℕ} {s e q η : ℝ}

open Filter
def proposals (n : ℕ) := ⌈(n:ℝ)^((1:ℝ)/5)⌉₊

theorem length_spec (hn : 10 ≤ log n) (ht : 0<T) :
    T*log n ≤ (length n T:ℝ) ∧ (length n T:ℝ) ≤ T*(6/5*log n) := by
  have np : 0 < (n:ℝ) := by
    by_contra! h
    have := le_antisymm h (Nat.cast_nonneg n)
    rw [this,log_zero] at hn
    norm_num at hn
  have l := Nat.le_ceil (T*log (2*n:ℝ))
  have w : 0 ≤ T*log (2*n:ℝ) := by
    rw [log_mul (by norm_num) np.ne']
    exact mul_nonneg (by positivity) (by linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)])
  have u := Nat.ceil_lt_add_one w
  unfold length
  rw [log_mul (by norm_num) np.ne'] at l u ⊢
  have t : 1≤(T:ℝ) := by exact_mod_cast ht
  constructor
  · nlinarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  · nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem scale (hn : 10 ≤ log n) (hn1 : 1≤(n:ℝ)) (ht : 0<T)
    (hl : 100*log n ≤ (n:ℝ)^((1:ℝ)/80))
    (hu : (T:ℝ) ≤ 65*(n:ℝ)^((1:ℝ)/2)) :
    (length n T*(proposals n+2))^2 ≤ n*T ∧
      due n (length n T) (proposals n) (speed T) ≤ 3/(n:ℝ)^2 := by
  have np : 0 < (n:ℝ) := by linarith
  have tp : 0 < (T:ℝ) := by positivity
  have dl : (n:ℝ)^((1:ℝ)/5) ≤ (proposals n:ℝ) := Nat.le_ceil _
  have du : (proposals n:ℝ)+2 ≤ 4*(n:ℝ)^((1:ℝ)/5) := by
    have z : (proposals n:ℝ) < (n:ℝ)^((1:ℝ)/5)+1 := Nat.ceil_lt_add_one (by positivity)
    linarith [one_le_rpow hn1 (by norm_num : (0:ℝ) ≤ 1/5)]
  have l := (length_spec hn ht).2
  constructor
  · have v : (length n T:ℝ)*(proposals n+2:ℝ) ≤
        T*((n:ℝ)^((1:ℝ)/80)/10*(n:ℝ)^((1:ℝ)/5)) := by
      apply (mul_le_mul l du (by positivity) (by nlinarith)).trans
      linarith only [mul_le_mul_of_nonneg_left (show 48*log n ≤ (n:ℝ)^((1:ℝ)/80) by linarith)
        (by positivity : 0 ≤ (T:ℝ)*(n:ℝ)^((1:ℝ)/5))]
    suffices ((length n T:ℝ)*(proposals n+2:ℝ))^2 ≤ n*(T:ℝ) by exact_mod_cast this
    apply (pow_le_pow_left₀ (by positivity) v 2).trans
    rw [mul_pow,sq (T:ℝ),mul_assoc,mul_comm (n:ℝ)]
    apply mul_le_mul_of_nonneg_left _ tp.le
    apply (mul_le_mul_of_nonneg_right hu (sq_nonneg _)).trans
    rw [mul_pow,div_pow,← Real.rpow_mul_natCast np.le,← Real.rpow_mul_natCast np.le]
    have u : (n:ℝ)^((1:ℝ)/2)*(n:ℝ)^((1:ℝ)/80*↑(2:ℕ))*(n:ℝ)^((1:ℝ)/5*↑(2:ℕ)) ≤ n := by
      rw [← Real.rpow_add np,← Real.rpow_add np]
      exact (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num :
        (1:ℝ)/2+1/80*↑(2:ℕ)+1/5*↑(2:ℕ) ≤ 1)).trans_eq (rpow_one _)
    linarith
  · let a := 4*(5/4*speed T*length n T)
    have pa : 0 ≤ a := by unfold a speed;positivity
    have ua : a ≤ 3/16*log n := by
      unfold a speed
      field_simp
      linarith
    have d : (n:ℝ)^(-(3/16:ℝ)) ≤ exp (-a) := by
      rw [Real.rpow_def_of_pos np]
      exact exp_monotone (by linarith)
    have q : 2*log n ≤ proposals n*exp (-a) := by
      apply le_trans _ (mul_le_mul dl d (by positivity) (by positivity))
      rw [←Real.rpow_add np,show (1:ℝ)/5 + -(3/16:ℝ) = 1/80 by norm_num]
      linarith
    have risk : (1-exp (-a))^(proposals n) ≤ 1/(n:ℝ)^2 := by
      apply (pow_le_pow_left₀ (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith)))
        (show 1-exp (-a) ≤ exp (-exp (-a)) by linarith [add_one_le_exp (-exp (-a))]) _).trans
      rw [← Real.exp_nat_mul,one_div,← Real.exp_log (pow_pos np 2),←exp_neg,log_pow,exp_le_exp]
      push_cast;linarith
    have t : 2*n/(n:ℝ)^4 ≤ 2/(n:ℝ)^2 := by field_simp; nlinarith
    unfold due
    apply (add_le_add t risk).trans_eq
    rw [←add_div];norm_num

#print axioms scale
end
end Review.Engine
