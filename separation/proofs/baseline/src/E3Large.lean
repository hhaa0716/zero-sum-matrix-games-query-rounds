import E3Resize

namespace RangeProof
open Real
theorem large {n N K : ℕ} {s : ℝ} (hk : 1 ≤ K) (hn : (n:ℝ) ≤ 16*K*N)
    (hl : 16*(K:ℝ) ≤ N) (hg : 1000000*(K:ℝ)^2 ≤ Real.log N)
    (hs : 1/(800*(K:ℝ)) ≤ s) : F n s ≤ (40000000*(K:ℝ)^3)*N*Real.log (Real.log N) := by
  have h : (1:ℝ) ≤ K := by exact_mod_cast hk
  have kp : 0 < (K:ℝ) := by linarith
  have sp : 0 < s := lt_of_lt_of_le (by positivity) hs
  have lg : 4 ≤ log N := by nlinarith
  have l0 : 0 ≤ log (log N) := log_nonneg (by linarith)
  by_cases e : n=0
  · subst n;unfold F;simp;positivity
  have p : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero e
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero e
  have ln := log_nonneg n1
  have f : 1 ≤ 640000*(K:ℝ)^2*s^2 := by
    have t := (div_le_iff₀ (by positivity : 0 < 800*(K:ℝ))).mp hs
    nlinarith [sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1) (by positivity : 0 ≤ s*(800*K)) |>.mpr t]
  have x : log n ≤ 2*log N := by
    have a := log_le_log p (hn.trans (show 16*(K:ℝ)*N ≤ (N:ℝ)^2 by nlinarith))
    rw [log_pow] at a;push_cast at a;exact a
  have y : D n s ≤ 2*log N*log N := by
    apply (min_le_right ..).trans
    rw [div_le_iff₀ (by positivity : 0<s^2)]
    have b : 1 ≤ log N*s^2 := by nlinarith [mul_le_mul_of_nonneg_right hg (sq_nonneg s)]
    nlinarith [mul_le_mul_of_nonneg_left b (show 0 ≤ log N by linarith)]
  have d : 0 ≤ D n s := le_min (by positivity) (by positivity)
  have l := log_le_log (show 0 < 1+D n s by positivity)
    (show 1+D n s ≤ (log N)^3 by
      nlinarith [mul_le_mul_of_nonneg_right lg (sq_nonneg (log N))])
  rw [log_pow] at l;push_cast at l
  have z : (n:ℝ)/s^2 ≤ 10240000*(K:ℝ)^3*N := by
    rw [div_le_iff₀ (by positivity : 0<s^2)]
    nlinarith [mul_le_mul_of_nonneg_left f (show 0 ≤ (K:ℝ)*N by positivity)]
  apply (mul_le_mul z l (log_nonneg (by linarith)) (by positivity)).trans
  linarith [show 0 ≤ (K:ℝ)^3*N*log (log N) by positivity]

#print axioms large
end RangeProof

