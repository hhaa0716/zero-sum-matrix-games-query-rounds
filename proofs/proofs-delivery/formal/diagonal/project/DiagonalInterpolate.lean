import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! Scale interpolation for the binary hidden-prefix construction.
Taking an integer base after the input dimension is supplied loses at most
a factor of three in realized dimension, uniformly in the prefix length. -/
namespace Paper01.DiagonalInterpolate

theorem bracket {n D L : ℕ} {x : ℝ} (hn : 0 < n) (hD : 0 < D) (hL : 0 < L)
    (hx : x = Real.log (n : ℝ)) (hx4 : 4 ≤ x) (hDx : (D : ℝ) ≤ x)
    (hLx : 10 * (L : ℝ) * Real.log x ≤ x) :
    ∃ m : ℕ, 2 ≤ m ∧ D*m^L ≤ n ∧
      (n : ℝ) ≤ 3*(D : ℝ)*(m : ℝ)^L ∧ x^9/2 ≤ (m : ℝ) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hL1 : 1 ≤ (L : ℝ) := by exact_mod_cast hL
  have hx' : 0 < x := by linarith
  have hlog : 1 ≤ Real.log x := by
    apply (Real.le_log_iff_exp_le hx').2
    linarith [Real.exp_one_lt_three]
  have hdlog : Real.log (D : ℝ) ≤ Real.log x := Real.log_le_log hD' hDx
  let r := (x - Real.log (D : ℝ)) / (L : ℝ)
  let y := Real.exp r
  let m := ⌊y⌋₊
  have hypos : 0 < y := Real.exp_pos _
  have hexp : (D : ℝ) * y^L = (n : ℝ) := by
    have eqn : (L : ℝ) * r = x - Real.log (D : ℝ) := by dsimp [r]; field_simp
    dsimp [y]
    rw [← Real.exp_nat_mul, eqn, Real.exp_sub, hx, Real.exp_log hn', Real.exp_log hD']
    field_simp
  have hroot : 9 * Real.log x ≤ r := by
    dsimp [r]
    apply (le_div_iff₀ hL').2
    nlinarith [mul_nonneg (sub_nonneg.mpr hL1) (show 0 ≤ Real.log x by linarith)]
  have hy : x^9 ≤ y := by
    have H := Real.exp_le_exp.mpr hroot
    calc
      x^9 = Real.exp (9 * Real.log x) := by
        rw [show (9:ℝ)=((9:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log hx']
      _ ≤ y := H
  have hmx : (m : ℝ) ≤ y := Nat.floor_le hypos.le
  have hmy : y < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hxpow : 2*x ≤ x^9 := by
    have h8 : (4:ℝ)^8 ≤ x^8 := pow_le_pow_left₀ (by norm_num) hx4 8
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right h8 hx'.le]
  have hm9 : x^9/2 ≤ (m : ℝ) := by linarith
  have hxm : x ≤ (m : ℝ) := by linarith
  have hm2 : 2 ≤ m := by exact_mod_cast (show (2:ℝ) ≤ (m:ℝ) by linarith)
  have hmpos : 0 < (m : ℝ) := by linarith
  have hlxm : (L : ℝ) ≤ (m : ℝ) := by
    nlinarith [mul_nonneg hL'.le (sub_nonneg.mpr hlog)]
  have fit : (D:ℝ) * (m:ℝ)^L ≤ n := by
    rw [← hexp]; gcongr
  have hyfactor : y ≤ (m : ℝ) * Real.exp (1 / (m : ℝ)) := by
    have e := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1/(m:ℝ))) hmpos.le
    have a : (m:ℝ) * (1/(m:ℝ)+1) = m+1 := by field_simp; ring
    linarith
  have hfactor : (Real.exp (1/(m : ℝ)))^L ≤ 3 := by
    rw [← Real.exp_nat_mul]
    refine (Real.exp_le_exp.mpr ?_).trans Real.exp_one_lt_three.le
    simpa [div_eq_mul_inv] using (div_le_one hmpos).mpr hlxm
  refine ⟨m,hm2,by exact_mod_cast fit,?_,hm9⟩
  calc
    (n : ℝ) = (D : ℝ) * y^L := hexp.symm
    _ ≤ (D : ℝ) * ((m:ℝ) * Real.exp (1/(m:ℝ)))^L := by gcongr
    _ = (D : ℝ) * (m:ℝ)^L * (Real.exp (1/(m:ℝ)))^L := by rw [mul_pow]; ring
    _ ≤ (D : ℝ) * (m:ℝ)^L * 3 := by gcongr
    _ = _ := by ring

#print axioms bracket
end Paper01.DiagonalInterpolate

