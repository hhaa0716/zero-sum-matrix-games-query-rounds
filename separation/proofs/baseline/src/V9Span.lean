import V2Priors
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Matched
open Finset Real
noncomputable section

theorem narrow {l : ℝ} (hl : 1 ≤ l) :
    ∃ B : ℝ, 0<B ∧ B ≤ 1000000*l^2 ∧ ∀ (n : ℕ) (s : ℝ), 1 ≤ log n → 0 < s →
      Nonempty (Pair ⌈40*log n⌉₊ s B (1/(n:ℝ)^(1/l))) := by
  have p : 0<l := by linarith
  let δ := 1/l
  let v := δ/41
  have hv : 0<v := by unfold v δ; positivity
  have vl : v≤1 := by
    unfold v δ
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<41),div_le_iff₀ p]
    linarith
  have hx : 1 < cosh v := (one_lt_cosh (x:=v)).mpr hv.ne'
  refine ⟨span (cosh v),span_pos hx,?_,?_⟩
  · have ep := exp_pos v
    have e1 := add_one_le_exp v
    have e2 := (exp_le_exp.mpr vl).trans (show exp 1 ≤ 3 by linarith [exp_one_lt_d9])
    have c : 2*(cosh v-1)*exp v = (exp v-1)^2 := by
      rw [cosh_eq,exp_neg]
      field_simp
      ring
    have b : v^2 ≤ 6*(cosh v-1) := by
      nlinarith [mul_le_mul_of_nonneg_left e2 (sub_nonneg.mpr hx.le)]
    have e : v^2*(41*l)^2 = 1 := by
      rw [← mul_pow,show v*(41*l) = 1 by unfold v δ;field_simp,one_pow]
    have w := mul_le_mul_of_nonneg_right b (sq_nonneg (41*l))
    unfold span stretch
    rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith : 0 < cosh v-1)]
    linarith only [e,w,mul_le_mul_of_nonneg_right (show 1 ≤ l^2 by nlinarith)
      (show 0 ≤ cosh v-1 by linarith)]
  intro n s hn hs
  have hn0 : 0 < (n:ℝ) := by
    by_contra! h
    have : (n:ℝ) = 0 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
    rw [this,log_zero] at hn
    linarith
  apply construct _ hv hs
  apply one_div_le_one_div_of_le (exp_pos _)
  rw [Real.rpow_def_of_pos hn0]
  apply exp_le_exp.mpr
  have hc : (⌈40*log n⌉₊:ℝ) ≤ 41*log n := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 40*log n by linarith)]
  exact (mul_le_mul_of_nonneg_right hc hv.le).trans_eq (by unfold v;ring)


#print axioms narrow
end
end Matched
