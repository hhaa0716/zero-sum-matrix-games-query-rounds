import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

/-! Paper 01, §5: the numerical no-abort threshold for the count of
rows with H marks. The singleton matrix n=1 is queried directly. -/

namespace Paper01.Upper.MarkCounts

/-- The specific choice H=⌈1/a⌉+1 satisfies the required strict exponent. -/
theorem cutoff_exponent {a : ℝ} (ha : 0 < a) :
    1 < a * ((⌈1 / a⌉₊ + 1 : ℕ) : ℝ) := by
  have hle := Nat.le_ceil (1 / a)
  have hmul : 1 ≤ a * (⌈1 / a⌉₊ : ℝ) := by
    have hp := mul_le_mul_of_nonneg_left hle ha.le
    rwa [mul_one_div_cancel (ne_of_gt ha)] at hp
  push_cast
  nlinarith

/-- For t ≤ T, η=n^(-a)/T and aH>1,
n * choose(t,H) * η^H ≤ n^(1-aH) < 1. -/
theorem binomial_lt_one {n T t H : ℕ} {a : ℝ} (hn : 1 < n)
    (hT : 0 < T) (ht : t ≤ T) (hexp : 1 < a * (H : ℝ)) :
    (n : ℝ) * (t.choose H : ℝ) * ((n : ℝ) ^ (-a) / (T : ℝ)) ^ H < 1 := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by linarith
  have hT' : 0 < (T : ℝ) := by exact_mod_cast hT
  have hchoose : (t.choose H : ℝ) ≤ (T : ℝ) ^ H := by
    exact_mod_cast ((Nat.choose_le_pow t H).trans (Nat.pow_le_pow_left ht H))
  have hp : 0 ≤ ((n : ℝ) ^ (-a) / (T : ℝ)) ^ H := by positivity
  calc
    _ ≤ (n : ℝ) * (T : ℝ)^H * ((n : ℝ) ^ (-a) / (T : ℝ)) ^ H :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hchoose hnpos.le) hp
    _ = (n : ℝ) * ((n : ℝ)^(-a)) ^ H := by rw [div_pow]; field_simp
    _ = (n : ℝ) ^ (1 - a * (H : ℝ)) := by
      rw [show 1 - a * (H:ℝ) = 1 + (-a) * (H : ℝ) by ring,
        Real.rpow_add hnpos, Real.rpow_one, Real.rpow_mul hnpos.le,
        Real.rpow_natCast]
    _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hn' (by linarith)

/-- With the paper's exact H, a natural-valued count below the binomial
bound vanishes, including on the last of the T rounds. -/
theorem zero_at_cutoff {n T t count : ℕ} {a : ℝ} (hn : 1 < n)
    (hT : 0 < T) (ht : t ≤ T) (ha : 0 < a)
    (hcount : (count : ℝ) ≤ (n : ℝ) * (t.choose (⌈1/a⌉₊+1) : ℝ) *
      ((n:ℝ)^(-a)/(T:ℝ))^(⌈1/a⌉₊+1)) : count = 0 := by
  have hlt := hcount.trans_lt (binomial_lt_one hn hT ht (cutoff_exponent ha))
  have h : count < 1 := by exact_mod_cast hlt
  omega

#print axioms zero_at_cutoff

end Paper01.Upper.MarkCounts
