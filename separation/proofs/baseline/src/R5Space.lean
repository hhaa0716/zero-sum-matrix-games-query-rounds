import R5Log

namespace RoundBudget
open Real
open scoped Classical
noncomputable section
variable {n R : ℕ} {s p q : ℝ}

variable {x y : ℝ} {r : ℕ}

theorem logs_small (h : 300 ≤ log x) (xp : 0 < x) : 9*(log x)^2 ≤ x := by
  have u : log x/3 ≤ exp (log x/3) := by linarith [add_one_le_exp (log x/3)]
  have b := pow_le_pow_left₀ (by linarith : 0≤log x/3) u 3
  rw [←exp_nat_mul,show (↑(3:ℕ):ℝ)*(log x/3) = log x by push_cast; ring,exp_log xp] at b
  linarith only [b,mul_le_mul_of_nonneg_right h (sq_nonneg (log x)),sq_nonneg (log x)]

theorem ceil_power (h : 2 ≤ x) (k : ℕ) :
    log (⌈x^k⌉₊:ℝ) ≤ (k+1:ℕ)*log x := by
  have xp : 0<x := by linarith
  have a := Nat.ceil_lt_add_one (show 0≤x^k by positivity)
  have b := one_le_pow₀ (by linarith : 1 ≤ x) (n:=k)
  have e := mul_le_mul_of_nonneg_left h (show 0≤x^k by positivity)
  have u : (⌈x^k⌉₊:ℝ) ≤ x^(k+1) := by rw [pow_succ]; linarith
  have v := Nat.le_ceil (x^k)
  rw [←log_pow]
  exact log_le_log (by linarith) u

theorem wide_fit (hn : 1200 ≤ log (n:ℝ)) (he : 300 ≤ log (log n))
    (hr : (r:ℝ) ≤ log (log n)) :
    ⌈(log (n:ℝ))^3⌉₊ ^ r * ⌈(log (n:ℝ))^4⌉₊ ≤ n := by
  let x := log (n:ℝ)
  have xp : 0<x := by unfold x;linarith
  have np : 0 < (n:ℝ) := by
    by_contra! e
    have z := le_antisymm e (Nat.cast_nonneg n)
    rw [z,log_zero] at hn;linarith
  have c3 := Nat.le_ceil (x^3)
  have c4 := Nat.le_ceil (x^4)
  have z : 0 < (⌈x^3⌉₊:ℝ) := (by positivity : 0<x^3).trans_le c3
  have m : 0 < (⌈x^4⌉₊:ℝ) := (by positivity : 0<x^4).trans_le c4
  have x2 : 2≤x := by unfold x;linarith
  suffices (⌈x^3⌉₊:ℝ)^r * (⌈x^4⌉₊:ℝ) ≤ n by exact_mod_cast this
  rw [←log_le_log_iff (by positivity) np,log_mul (by positivity) m.ne',log_pow]
  have a := ceil_power x2 3
  have b := ceil_power x2 4
  push_cast at a b
  have v : 300 ≤ log x := he
  have r1 : (r:ℝ) ≤ log x := hr
  change _ ≤ x
  linarith only [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) r),b,
    mul_le_mul_of_nonneg_right r1 (by linarith : 0≤log x),
    mul_le_mul_of_nonneg_right v (by linarith : 0≤log x),logs_small v xp,sq_nonneg (log x)]

theorem wide_tail (hn : 1200 ≤ log (n:ℝ)) (hp : 1 ≤ s*log n) :
    (n:ℝ)*exp (-((⌈(log (n:ℝ))^4⌉₊:ℝ)*((s/4)^2/8))) ≤ 1/32 := by
  let x := log (n:ℝ)
  have x1 : 1200 ≤ x := hn
  have np : 0 < (n:ℝ) := by
    by_contra! e
    have z := le_antisymm e (Nat.cast_nonneg n)
    rw [z,log_zero] at hn;linarith
  have a := pow_le_pow_left₀ zero_le_one hp 2
  have a' : 1 ≤ (s*x)^2 := by simpa [x] using a
  have b := mul_le_mul_of_nonneg_right a' (sq_nonneg x)
  have c := mul_le_mul_of_nonneg_right (Nat.le_ceil (x^4)) (sq_nonneg s)
  have u : 2*x ≤ (⌈x^4⌉₊:ℝ)*((s/4)^2/8) := by
    linarith only [b,c,mul_le_mul_of_nonneg_right x1 (by linarith : 0≤x),
      show 0<x by linarith]
  change (n:ℝ)*exp (-((⌈x^4⌉₊:ℝ)*((s/4)^2/8))) ≤ 1/32
  rw [←log_le_log_iff (by positivity) (by positivity),log_mul np.ne' (by positivity),log_exp,
    log_div (by norm_num) (by norm_num),log_one]
  change x+_ ≤ _
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32)]

#print axioms wide_fit
#print axioms wide_tail
end
end RoundBudget

