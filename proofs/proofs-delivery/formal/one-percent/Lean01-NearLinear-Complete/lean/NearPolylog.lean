import NearModel
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Relating the near-linear budget definition to the polylogarithmic
example in the opening paragraph of section 10. -/
namespace Paper01.NearPolylog
open Filter Asymptotics NearModel

theorem polylog_nearlinear (q : ℕ → ℝ) (k : ℕ) {C : ℝ} (hC : 0 < C)
    (budget : ∀ᶠ n : ℕ in atTop, q n ≤ C*(n:ℝ)*(Real.log (2*(n:ℝ)))^k) :
    NearLinear q := by
  intro δ hδ
  have lim := (isLittleO_log_rpow_rpow_atTop (k:ℝ) hδ).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have pos : 0<C*(2:ℝ)^k := by positivity
  have ev := Asymptotics.isLittleO_iff.mp lim (one_div_pos.mpr pos)
  apply Filter.eventually_atTop.mp
  filter_upwards [budget,ev,eventually_ge_atTop 2] with n bound hg hn
  have hn₂ : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n:ℝ) := by linarith
  have hl := Real.log_le_log (by norm_num : (0:ℝ)<2) hn₂
  have lpos : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by linarith)
  have h2n : 0 ≤ Real.log (2*(n:ℝ)) := Real.log_nonneg (by linarith)
  have hd : Real.log (2*(n:ℝ)) ≤ 2*Real.log (n:ℝ) := by
    rw [Real.log_mul (by norm_num) hn₀.ne']
    linarith
  have hscalar : (Real.log (n:ℝ))^k ≤ 1/(C*2^k)*(n:ℝ)^δ := by
    simpa only [Function.comp_apply, Real.rpow_natCast, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg lpos k), abs_of_pos (Real.rpow_pos_of_pos hn₀ δ)] using hg
  calc
    q n ≤ _ := bound
    _ ≤ C*(n:ℝ)*(2*Real.log (n:ℝ))^k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h2n hd k) (by positivity)
    _ = C*(n:ℝ)*(2^k*(Real.log (n:ℝ))^k) := by rw [mul_pow]
    _ ≤ C*(n:ℝ)*(2^k*(1/(C*2^k)*(n:ℝ)^δ)) := by gcongr
    _ = (n:ℝ)^(1+δ) := by
      rw [Real.rpow_add hn₀, Real.rpow_one]
      field_simp

end Paper01.NearPolylog
