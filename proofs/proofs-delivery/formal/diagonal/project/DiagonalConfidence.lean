import DiagParameter
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform confidence estimates when the number of trials grows with dimension. -/
namespace Paper01.DiagonalConfidence
open Filter Asymptotics

/-- A fixed polynomial in the logarithm eventually costs at most one power of
the dimension. This comparison also includes additive constants in the log. -/
theorem polylog_le_dimension (c : ℝ) (hc : 0 < c) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, c * (1 + Real.log (n : ℝ)) ^ k ≤ n := by
  have small := (isLittleO_log_rpow_rpow_atTop (k : ℝ) (show (0 : ℝ) < 1 by norm_num)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have den : 0 < c * (2 : ℝ) ^ k := by positivity
  have small' := isLittleO_iff.mp small (one_div_pos.mpr den)
  have tend := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [small', tend.eventually_ge_atTop 1, eventually_ge_atTop 1] with n h hx hn
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
  change 1 ≤ Real.log (n : ℝ) at hx
  have scalar : (Real.log (n : ℝ)) ^ k ≤ 1 / (c * 2 ^ k) * (n : ℝ) := by
    simpa only [Function.comp_apply, Real.rpow_natCast, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (by linarith : 0 ≤ Real.log (n : ℝ)) k),
      Real.rpow_one, abs_of_pos hpos] using h
  calc
    c * (1 + Real.log (n : ℝ)) ^ k ≤ c * (2 * Real.log (n : ℝ)) ^ k := by
      gcongr
      linarith
    _ = (c * 2 ^ k) * (Real.log (n : ℝ)) ^ k := by rw [mul_pow]; ring
    _ ≤ (c * 2 ^ k) * (1 / (c * 2 ^ k) * (n : ℝ)) := by gcongr
    _ = n := by field_simp

/-- This version permits an arbitrary dimension-dependent confidence as
long as its reciprocal is eventually bounded by a fixed polylogarithm. -/
theorem from_polylog (ξ : ℕ → ℝ) {c : ℝ} (hc : 0 < c) (k : ℕ)
    (h : ∀ᶠ n : ℕ in atTop, 1 / (c * (1 + Real.log (n : ℝ)) ^ k) ≤ ξ n) :
    ∀ᶠ n : ℕ in atTop, -Real.log (ξ n) ≤ Real.log (n : ℝ) := by
  filter_upwards [h, polylog_le_dimension c hc k, eventually_ge_atTop 1] with n hx hyn hn
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have den : 0 < c * (1 + Real.log (n : ℝ)) ^ k := by positivity
  have low : 1 / (n : ℝ) ≤ ξ n := (one_div_le_one_div_of_le den hyn).trans hx
  have mono := Real.log_le_log (one_div_pos.mpr hpos) low
  rw [one_div, Real.log_inv] at mono
  linarith

/-- In the terminal grid, the threshold count is of order √log n, the step
count is at most linear in log n, and all failures share the denominator 72. -/
theorem terminal
    (hM : ∀ᶠ n : ℕ in atTop, (DiagParams.intervals n : ℝ) + 1 ≤ 4 * Real.sqrt (DiagParams.L n))
    (hT : ∀ᶠ n : ℕ in atTop, (DiagParams.steps n : ℝ) ≤ 1400 * DiagParams.L n) :
    ∀ᶠ n : ℕ in atTop, -Real.log (DiagParams.xi n) ≤ DiagParams.L n := by
  apply from_polylog DiagParams.xi (c := 72 * 4 * 1401) (by norm_num) 2
  have tend := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hM, hT, tend.eventually_ge_atTop 1] with n hm ht hx
  change 1 ≤ DiagParams.L n at hx
  have root : Real.sqrt (DiagParams.L n) ≤ DiagParams.L n := by
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ DiagParams.L n), Real.sqrt_nonneg (DiagParams.L n)]
  have m : (DiagParams.intervals n : ℝ) + 1 ≤ 4 * (1 + DiagParams.L n) := by linarith
  have t : (DiagParams.steps n : ℝ) + 1 ≤ 1401 * (1 + DiagParams.L n) := by linarith
  unfold DiagParams.xi
  apply one_div_le_one_div_of_le (by positivity)
  calc
    _ ≤ 72 * (4 * (1 + DiagParams.L n)) * (1401 * (1 + DiagParams.L n)) := by gcongr
    _ = _ := by unfold DiagParams.L; ring

/-- The actual diagonal grid is covered for every sufficiently large dimension. -/
theorem actual :
    ∀ᶠ n : ℕ in atTop, -Real.log (DiagParams.xi n) ≤ DiagParams.L n :=
  terminal (DiagParameter.bounds.mono (fun _ hn => hn.mesh))
    (DiagParameter.bounds.mono (fun _ hn => hn.steps_lin))

end Paper01.DiagonalConfidence
