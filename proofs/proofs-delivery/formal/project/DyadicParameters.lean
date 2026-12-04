import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace Paper01.Upper

/-- Last dyadic scale used by the dense algorithm's piecewise-linear potential. -/
noncomputable def potentialDepth (n : ℕ) : ℕ := ⌈Real.logb 2 n⌉₊ + 1

/-- Logarithm (base two) of the clipping factor D used in §3. -/
noncomputable def clippingExponent (n : ℕ) (a : ℝ) : ℕ :=
  8 + ⌈a * Real.logb 2 (2 * (n : ℝ))⌉₊

theorem clippingExponent_min (n : ℕ) (a : ℝ) : 8 ≤ clippingExponent n a :=
  Nat.le_add_right _ _

theorem potentialDepth_covers {n : ℕ} (hn : 1 ≤ n) :
    1 / (2 : ℝ) ^ potentialDepth n ≤ 1 / (n : ℝ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by linarith
  have hle : Real.logb 2 n ≤ (potentialDepth n : ℝ) := by
    have hc := Nat.le_ceil (Real.logb 2 n)
    simp only [potentialDepth, Nat.cast_add, Nat.cast_one]
    linarith
  have hpow := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hnpos).mp hle
  rw [Real.rpow_natCast] at hpow
  exact one_div_le_one_div_of_le hnpos hpow

/-- Telescoping the potential and substituting the prescribed exponents gives C_a = 8/a. -/
theorem potential_charge_constant {n : ℕ} {a : ℝ} (hn : 1 ≤ n) (ha : 0 < a) :
    2 * ((potentialDepth n : ℝ) + 1) / ((clippingExponent n a : ℝ) - 4) ≤ 8 / a := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by linarith
  have hlog := Real.logb_nonneg (by norm_num : (1:ℝ) < 2) hn'
  have hfull : Real.logb 2 (2 * (n : ℝ)) = 1 + Real.logb 2 n := by
    rw [Real.logb_mul (by norm_num) hnpos.ne', Real.logb_self_eq_one (by norm_num)]
  have hL := Nat.ceil_lt_add_one hlog
  have hm := Nat.le_ceil (a * Real.logb 2 (2 * (n : ℝ)))
  rw [hfull] at hm
  have hmpos : 0 < (clippingExponent n a : ℝ) - 4 := by
    have h := clippingExponent_min n a
    apply sub_pos.mpr
    exact_mod_cast (by omega : 4 < clippingExponent n a)
  apply (div_le_div_iff₀ hmpos ha).mpr
  simp only [potentialDepth, clippingExponent, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, hfull]
  nlinarith [mul_nonneg ha.le hlog, mul_lt_mul_of_pos_right hL ha]

/-- The adaptive sampling parameter D grows by at most an absolute constant times n^a. -/
theorem clipping_factor_growth {n : ℕ} {a : ℝ} (hn : 1 ≤ n) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    (2 : ℝ) ^ clippingExponent n a ≤ 1024 * (n : ℝ) ^ a := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by linarith
  have hfull : Real.logb 2 (2 * (n : ℝ)) = 1 + Real.logb 2 n := by
    rw [Real.logb_mul (by norm_num) hnpos.ne', Real.logb_self_eq_one (by norm_num)]
  have hlog := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (show 1 ≤ 2*(n:ℝ) by linarith)
  have hceil := Nat.ceil_lt_add_one (mul_nonneg ha hlog)
  rw [hfull] at hceil
  have hupper : (clippingExponent n a : ℝ) ≤ 10 + Real.logb 2 n * a := by
    simp only [clippingExponent, Nat.cast_add, Nat.cast_ofNat, hfull]
    nlinarith
  calc
    (2 : ℝ) ^ clippingExponent n a = (2 : ℝ) ^ (clippingExponent n a : ℝ) :=
      (Real.rpow_natCast ..).symm
    _ ≤ (2 : ℝ) ^ ((10 : ℝ) + Real.logb 2 n * a) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hupper
    _ = 1024 * (n : ℝ) ^ a := by
      rw [Real.rpow_add (by norm_num), Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) hnpos]
      norm_num

#print axioms potentialDepth_covers
#print axioms potential_charge_constant
#print axioms clipping_factor_growth

end Paper01.Upper
