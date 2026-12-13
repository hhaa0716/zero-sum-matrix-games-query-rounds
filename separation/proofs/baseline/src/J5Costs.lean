import J5Service
namespace Review.Engine.Paired
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M K N T t b : ℕ} {s e q η H : ℝ}


theorem small (hn : 10 ≤ log n) (hn1 : 1≤(n:ℝ)) (ht : 0<T)
    (hl : 100*log n ≤ (n:ℝ)^((1:ℝ)/80))
    (hu : (T:ℝ) ≤ 65*(n:ℝ)^((1:ℝ)/2)) :
    ((length n T:ℝ)*(proposals n+2:ℝ))^2 ≤ n*(T:ℝ)/log n := by
  have np : 0 < (n:ℝ) := by linarith
  have tp : 0 < (T:ℝ) := by positivity
  have du : (proposals n:ℝ)+2 ≤ 4*(n:ℝ)^((1:ℝ)/5) := by
    have z : (proposals n:ℝ) < (n:ℝ)^((1:ℝ)/5)+1 := Nat.ceil_lt_add_one (by positivity)
    linarith [one_le_rpow hn1 (by norm_num : (0:ℝ) ≤ 1/5)]
  have l := (length_spec hn ht).2
  have v : (length n T:ℝ)*(proposals n+2:ℝ) ≤
      T*((n:ℝ)^((1:ℝ)/80)/10*(n:ℝ)^((1:ℝ)/5)) := by
    apply (mul_le_mul l du (by positivity) (by nlinarith)).trans
    linarith only [mul_le_mul_of_nonneg_left (show 48*log n ≤ (n:ℝ)^((1:ℝ)/80) by linarith)
      (by positivity : 0 ≤ (T:ℝ)*(n:ℝ)^((1:ℝ)/5))]
  have lp : 0 < log n := by linarith
  rw [le_div_iff₀ lp]
  have hlog : log n ≤ (n:ℝ)^((1:ℝ)/80) := by linarith
  apply (mul_le_mul (pow_le_pow_left₀ (by positivity) v 2) hlog lp.le (by positivity)).trans
  rw [mul_pow,sq (T:ℝ),mul_assoc,mul_assoc,mul_comm (n:ℝ) (T:ℝ)]
  apply mul_le_mul_of_nonneg_left _ tp.le
  apply (mul_le_mul_of_nonneg_right hu (by positivity)).trans
  rw [mul_pow,div_pow,← Real.rpow_mul_natCast np.le,← Real.rpow_mul_natCast np.le]
  have u : (n:ℝ)^((1:ℝ)/2)*(n:ℝ)^((1:ℝ)/80*↑(2:ℕ))*(n:ℝ)^((1:ℝ)/5*↑(2:ℕ))*(n:ℝ)^((1:ℝ)/80) ≤ n := by
    rw [← Real.rpow_add np,← Real.rpow_add np,← Real.rpow_add np]
    exact (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num :
      (1:ℝ)/2+1/80*↑(2:ℕ)+1/5*↑(2:ℕ)+1/80 ≤ 1)).trans_eq (rpow_one _)
  linarith


def allowance (n T K N : ℕ) := 4*(N:ℝ)*T*K + 2048/log n * n*T^2

theorem cost_bound (hn : 10 ≤ log n) (hn1 : 1≤(n:ℝ)) (ht : 0<T)
    (hl : 100*log n ≤ (n:ℝ)^((1:ℝ)/80))
    (hu : (T:ℝ) ≤ 65*(n:ℝ)^((1:ℝ)/2)) (hN : 1≤N) :
    baseCost n T K N ≤ allowance n T K N := by
  have r := small hn hn1 ht hl hu
  have r' := mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α:=ℝ) T)
  have k' := mul_le_mul_of_nonneg_right (show 1 ≤ (N:ℝ) by exact_mod_cast hN)
    (by positivity : 0 ≤ (T:ℝ)*K)
  unfold baseCost fee allowance
  push_cast
  simp only [div_eq_mul_inv] at r' ⊢
  linarith only [r',k']

theorem error_bound (hn : 10 ≤ log n) (hn1 : 1≤(n:ℝ)) (ht : 0<T)
    (hl : 100*log n ≤ (n:ℝ)^((1:ℝ)/80))
    (hu : (T:ℝ) ≤ 65*(n:ℝ)^((1:ℝ)/2)) :
    risk n T (size n T) + 1/(n:ℝ) ≤ 4003/log n := by
  have v := cheap hn hn1 hl ht hu
  have np : 0 < (n:ℝ) := by linarith
  have lp : 0 < log n := by linarith
  have a : 1/(n:ℝ) ≤ 1/log n :=
    one_div_le_one_div_of_le lp (by linarith [log_le_sub_one_of_pos np])
  have b : 2*(n:ℝ)/n^4 ≤ 2/n := by
    rw [div_le_div_iff₀ (by positivity) np]
    nlinarith [show (n:ℝ)^2≤n^4 by exact pow_le_pow_right₀ hn1 (by norm_num)]
  unfold risk
  simp only [div_eq_mul_inv] at a b v ⊢
  linarith only [a,b,v]

def limit (n : ℕ) := ⌊(n:ℝ)/log (2*n:ℝ)⌋₊

theorem under_cap (hn : 10 ≤ log n) (hn1 : 1≤(n:ℝ)) (ht : 0<T) :
    allowance n T (size n T) (limit n) ≤ 12048*(n:ℝ)*T^2 := by
  have np : 0 < (n:ℝ) := by linarith
  have lp : 0 < log n := by linarith
  have lu : log n ≤ log (2*n:ℝ) := log_le_log np (by linarith)
  have cap : (limit n:ℝ) ≤ n/log n :=
    (Nat.floor_le (by exact div_nonneg np.le (lp.le.trans lu))).trans
      (div_le_div_of_nonneg_left np.le lp lu)
  have sizeu := (stage_length hn ht).2.2
  have c := mul_le_mul cap sizeu (by positivity) (by positivity)
  have e : (n:ℝ)/log n * (2500*T*log n) = 2500*n*T := by field_simp
  rw [e] at c
  have d : 2048/log n ≤ 2048 := (div_le_iff₀ lp).mpr (by linarith)
  unfold allowance
  linarith only [mul_le_mul_of_nonneg_right c (Nat.cast_nonneg (α:=ℝ) T),
    mul_le_mul_of_nonneg_right d (by positivity : 0 ≤ (n:ℝ)*T^2)]

#print axioms cost_bound
#print axioms error_bound
#print axioms under_cap
end
end Review.Engine.Paired