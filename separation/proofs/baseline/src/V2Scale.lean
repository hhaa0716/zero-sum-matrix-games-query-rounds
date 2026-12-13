import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Matched
open Real Filter
noncomputable section

theorem dominates {δ : ℝ} (hδ : 0 < δ) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, C*log n ≤ (n:ℝ)^δ := by
  have h := (isLittleO_log_rpow_atTop hδ).bound (show 0 < 1/C by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with n hn
  simp only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) δ)] at hn
  have le := (le_abs_self _).trans hn
  rw [one_div,inv_mul_eq_div,le_div_iff₀ hC,mul_comm] at le
  exact le

theorem power {α δ x s : ℝ} (hx : 1 ≤ x) (hd : δ = (1-2*α)/2)
    (hδ : 0 < δ) (hs : x^(-α) ≤ s) :
    x^δ ≤ x*(1/x^δ)*s^2 ∧ x^δ ≤ x*s^2 := by
  have hx0 : 0 < x := by linarith
  have le : (x^(-α))^2 ≤ s^2 := pow_le_pow_left₀ (by positivity) hs 2
  have h : x^δ ≤ x*(1/x^δ)*s^2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left le (by positivity))
    rw [← Real.rpow_mul_natCast hx0.le,one_div,← Real.rpow_neg hx0.le]
    have he : x^δ = x^((1:ℝ)+(-δ)+(-α*(↑(2:ℕ):ℝ))) := by
      congr 1;push_cast;linarith
    exact he.trans_le (by rw [Real.rpow_add hx0,Real.rpow_add hx0,Real.rpow_one])
  have le' : 1/x^δ ≤ 1 := one_div_le_one_div_of_le (by norm_num)
    (Real.one_le_rpow hx hδ.le) |>.trans (by norm_num)
  exact ⟨h,h.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hx0.le le') (sq_nonneg _))⟩

theorem scales {α B : ℝ} (hα : α < 1/2) (hB : 0 < B) :
    ∀ᶠ n : ℕ in atTop, 10 ≤ (n:ℝ) ∧ 1 ≤ log n ∧
    ∀ s : ℝ, (n:ℝ)^(-α) ≤ s →
    1280000*B^2*log n ≤ n*s^2 ∧ 100*log n < n*s^2 ∧
      48*log n ≤ (n:ℝ)*(1/(n:ℝ)^((1-2*α)/2))*s^2 := by
  let δ := (1-2*α)/2
  have hd : 0 < δ := by unfold δ;linarith
  have lt : Tendsto (fun n : ℕ => log n) atTop atTop := Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop
  filter_upwards [dominates hd (show 0 < 1280000*B^2 by positivity),
    dominates hd (show (0:ℝ) < 101 by norm_num),
    lt.eventually (eventually_ge_atTop 1),eventually_ge_atTop 10] with n h1 h2 h3 h4
  have hn : 10 ≤ (n:ℝ) := by exact_mod_cast h4
  refine ⟨hn,h3,?_⟩
  intro s hs
  obtain ⟨ha,hb⟩ := power (show 1 ≤ (n:ℝ) by linarith) rfl hd hs
  exact ⟨h1.trans hb,lt_of_lt_of_le (by linarith) hb,le_trans (by linarith) ha⟩

#print axioms scales
end
end Matched

