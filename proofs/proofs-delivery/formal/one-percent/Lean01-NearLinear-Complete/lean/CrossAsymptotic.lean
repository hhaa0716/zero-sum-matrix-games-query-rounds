import CrossLogSize
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Uniform query estimate, with the same constant for all positive dimensions
and all precisions in (0,1]. -/
namespace BinaryReduction.CrossParameters

noncomputable section

private theorem small_log (n : ℕ) (hn : 0 < n) :
    1 ≤ 2 * Real.log (2*(n:ℝ)) := by
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h := Real.log_le_log (by norm_num : (0:ℝ)<2) (by linarith : (2:ℝ) ≤ 2*n)
  linarith [Real.log_two_gt_d9]

private theorem support_bound (n : ℕ) (hn : 0 < n) (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) :
    ((k n s:ℝ)+1) * s^4 ≤ 20 * Real.log (2*(n:ℝ)) := by
  let ell := Real.log (2*(n:ℝ))
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0:ℝ)<n := by linarith
  have hlog2 : Real.log 2 ≤ ell :=
    Real.log_le_log (by norm_num) (by linarith)
  have hhalf : 1 ≤ 2*ell := small_log n hn
  have hell : 0 ≤ ell := by linarith
  have hlog4 : Real.log (4*(n:ℝ)) ≤ 2*ell := by
    rw [show 4*(n:ℝ) = 2*(2*(n:ℝ)) by ring,
      Real.log_mul (by norm_num) (by positivity)]
    change Real.log 2 + ell ≤ 2*ell
    linarith
  have hd : 0 < delta s := by unfold delta; positivity
  have hceil := (CrossCompress.supportSize_lt hn hd).le
  change (k n s:ℝ) ≤ Real.log (4*(n:ℝ)) / (2*(delta s)^2) + 1 at hceil
  have hmul := mul_le_mul_of_nonneg_right hceil (pow_nonneg hs.le 4)
  have hraw : Real.log (4*(n:ℝ)) / (2*(delta s)^2) * s^4 =
      Real.log (4*(n:ℝ)) * (2*(1+s)^2) := by
    unfold delta
    have hne : 1+s ≠ 0 := by positivity
    field_simp
  rw [add_mul, hraw, one_mul] at hmul
  have hs4 : s^4 ≤ 1 := pow_le_one₀ hs.le hs1
  have hs2 : (1+s)^2 ≤ (2:ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hproduct : Real.log (4*(n:ℝ)) * (2*(1+s)^2) ≤ (2*ell)*8 :=
    mul_le_mul hlog4 (by linarith) (by positivity) (by positivity)
  change ((k n s:ℝ)+1)*s^4 ≤ 20*ell
  linarith only [hmul, hproduct, hs4, hhalf]

/-- A bound uniform both in the precision and in the dimension. -/
theorem query_bound (n : ℕ) (hn : 0<n) (s : ℝ) (hs : 0<s) (hs1 : s≤1) :
    (Q n s : ℝ) ≤ 30000 * n * Real.log (2*(n:ℝ))^2 / s^5 := by
  let ell := Real.log (2*(n:ℝ))
  have hellHalf : 1 ≤ 2*ell := small_log n hn
  have hell : 0 ≤ ell := by linarith
  have hsupport : ((k n s:ℝ)+1)*s^4 ≤ 20*ell := support_bound n hn s hs hs1
  have hL := mul_le_mul_of_nonneg_right (L_bound n hn s) (pow_nonneg hs.le 4)
  have hsupport2 := mul_le_mul_of_nonneg_right hsupport hell
  have hL' : (L n s:ℝ)*s^4 ≤ 400*ell^2 := by
    change (L n s:ℝ)*s^4 ≤ (20*((k n s:ℝ)+1)*ell)*s^4 at hL
    nlinarith only [hL, hsupport2]
  have hkk : (k n s:ℝ)*s^4 ≤ 40*ell^2 := by
    have hab := mul_le_mul_of_nonneg_right hellHalf hell
    nlinarith only [hsupport, hab, pow_nonneg hs.le 4]
  have rates : (16*(L n s:ℝ)+2*(k n s:ℝ))*s^4 ≤ 6480*ell^2 := by
    linarith only [hL', hkk]
  have ht : (T s:ℝ)*s ≤ 4 := by
    have h := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1/s)).le
    have modest := mul_le_mul_of_nonneg_right h hs.le
    simp only [add_mul, one_div, inv_mul_cancel₀ hs.ne', one_mul] at modest
    unfold T N
    push_cast
    rw [one_div]
    linarith only [modest, hs1]
  have hn' : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hp := mul_le_mul ht rates (by positivity) (by norm_num)
  have hp' := mul_le_mul_of_nonneg_left hp hn'
  have cap : (Q n s:ℝ) ≤ (n:ℝ)*(T s:ℝ)*(16*(L n s:ℝ)+2*(k n s:ℝ)) := by
    exact_mod_cast (min_le_right (n^2) (n*T s*(16*L n s+2*k n s)))
  have cap' := mul_le_mul_of_nonneg_right cap (pow_nonneg hs.le 5)
  change (Q n s : ℝ) ≤ 30000*n*ell^2/s^5
  apply (le_div_iff₀ (pow_pos hs 5)).mpr
  nlinarith only [hp', cap', mul_nonneg hn' (sq_nonneg ell)]

#print axioms query_bound
end
end BinaryReduction.CrossParameters
