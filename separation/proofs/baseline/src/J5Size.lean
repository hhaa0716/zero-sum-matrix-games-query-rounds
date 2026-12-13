import J5Walsh
import Mathlib.Analysis.Complex.ExponentialBounds
namespace J5Hard
open Matched J5Hull Finset Real
open scoped Classical
noncomputable section
variable {J : Type} [Fintype J] [Nonempty J] {k n N : ℕ}

variable {s d x : ℝ} {h : ℕ}

theorem powers (hx : 1 ≤ x) : ∃ h : ℕ, (2:ℝ)^h ≤ x ∧ x ≤ 2*2^h := by
  have p : 0 < x := by linarith
  have l : 0 < log 2 := log_pos (by norm_num)
  let h := ⌊log x/log 2⌋₊
  have a : (h:ℝ) ≤ log x/log 2 := Nat.floor_le (div_nonneg (log_nonneg hx) l.le)
  have b : log x/log 2 < (h:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨h,(log_le_log_iff (by positivity) p).mp ?_,
    (log_le_log_iff p (by positivity)).mp ?_⟩
  · rw [log_pow];exact (le_div_iff₀ l).mp a
  · rw [log_mul (by norm_num) (by positivity),log_pow]
    linarith [(div_lt_iff₀ l).mp b]

theorem groups (hx : 1000000 ≤ x) :
    ∃ k : ℕ, 0 < k ∧ x ≤ 10^6*√(k:ℝ) ∧ 10^5*√(k:ℝ) ≤ x := by
  let k := ⌊x^2/10^10⌋₊
  have a : (k:ℝ) ≤ x^2/10^10 := Nat.floor_le (by positivity)
  have b : x^2/10^10 < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have p : 0 < (k:ℝ) := by nlinarith
  have e := Real.sq_sqrt p.le
  have y := Real.sqrt_nonneg (k:ℝ)
  refine ⟨k,by exact_mod_cast p,?_,?_⟩ <;> nlinarith

theorem inflate (hk : 0 < k) (hs : 0 < s) (small : 10^5 * √(k:ℝ)*s ≤ 1) :
    ∃ h : ℕ, 8192*s*k*width (Word h) ≤ √(k:ℝ) ∧
      √(k:ℝ) ≤ 16384*s*k*width (Word h) := by
  have p : 0 < √(k:ℝ) := by positivity
  have a : 1 ≤ 1/(8192*s*√(k:ℝ)) := (one_le_div (by positivity)).mpr (by linarith)
  obtain ⟨h,l,u⟩ := powers a
  have b := (le_div_iff₀ (by positivity)).mp l
  have c := (div_le_iff₀ (by positivity)).mp u
  refine ⟨h,?_⟩
  rw [width,card,Nat.cast_pow,Nat.cast_ofNat]
  have e := Real.sq_sqrt (Nat.cast_nonneg k)
  have f := congrArg (fun z : ℝ => s*2^h*z) e
  constructor <;> linarith only [f,mul_le_mul_of_nonneg_right b p.le,mul_le_mul_of_nonneg_right c p.le]

theorem enough (hs : 0 < s) (hs1 : s < 1) (wide : 1000000 ≤ (n:ℝ)*s)
    (logbound : 4*(k:ℝ) ≤ log (2+n*s)) (wh : s*width (Word h) ≤ 1) :
    4*(2:ℝ)^k*(width (Word h)+k) ≤ n := by
  have f : (2:ℝ)^k * 8 ≤ (n:ℝ)*s := by
    have l : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have e : ((2:ℝ)^k)^2 ≤ 2+n*s := by
      apply (log_le_log_iff (by positivity) (by positivity)).mp
      rw [log_pow,log_pow]
      norm_num
      linarith [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg k),Nat.cast_nonneg (α:=ℝ) k]
    nlinarith [sq_nonneg ((n:ℝ)*s-1000)]
  have g : ((2:ℝ)^k)^2 * 8 ≤ (n:ℝ)*s := by
    have l : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have e : (((2:ℝ)^k)^2)^2 ≤ 2+n*s := by
      apply (log_le_log_iff (by positivity) (by positivity)).mp
      rw [log_pow,log_pow,log_pow]
      norm_num
      linarith [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg k)]
    nlinarith [sq_nonneg ((n:ℝ)*s-1000)]
  have h1 : (k:ℝ) ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n:=k)).le
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (2:ℝ)^k by positivity)
  have n' := mul_le_of_le_one_right (Nat.cast_nonneg n) hs1.le
  have top : 4*(2:ℝ)^k*width (Word h) ≤ n/2 := by
    apply le_of_mul_le_mul_left _ hs
    linarith only [f,mul_le_mul_of_nonneg_right wh (show 0 ≤ (2:ℝ)^k by positivity)]
  linarith only [top,h2,g,n']

#print axioms enough
#print axioms inflate
end
end J5Hard