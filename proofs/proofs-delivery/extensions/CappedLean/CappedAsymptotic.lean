import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! The numerical change of parameters in Appendix F.8. The budget
multiplier is a function of dimension and need not be monotone. -/

namespace Capped.Asymptotic
open Filter Asymptotics
open scoped Topology
noncomputable section

def x (n : ℕ) : ℝ := Real.log (n : ℝ)

def scale (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  min (x n / 10) (Real.log (1 + g n) / 4)

theorem x_tendsto : Tendsto x atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))

theorem scale_tendsto {g : ℕ → ℝ} (hg : Tendsto g atTop atTop) :
    Tendsto (scale g) atTop atTop := by
  have h₁ : Tendsto (fun n => x n / 10) atTop atTop :=
    x_tendsto.atTop_div_const (by norm_num)
  have h₂ : Tendsto (fun n => 1 + g n) atTop atTop :=
    tendsto_atTop.2 fun a => (hg.eventually_ge_atTop (a-1)).mono (by intro n h; linarith)
  have h₃ : Tendsto (fun n => Real.log (1 + g n) / 4) atTop atTop :=
    (Real.tendsto_log_atTop.comp h₂).atTop_div_const (by norm_num)
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [h₁.eventually_ge_atTop a, h₃.eventually_ge_atTop a] with n hn hm
  exact le_min hn hm

theorem scale_range {g : ℕ → ℝ} (hg : Tendsto g atTop atTop) :
    ∀ᶠ n in atTop, 4 ≤ scale g n ∧ scale g n ≤ x n / 10 := by
  filter_upwards [(scale_tendsto hg).eventually_ge_atTop 4] with n hn
  exact ⟨hn, min_le_left _ _⟩

theorem batches_littleO {g : ℕ → ℝ} (hg : Tendsto g atTop atTop) :
    (fun n => x n / Real.sqrt (scale g n)) =o[atTop] x := by
  apply isLittleO_iff.mpr
  intro c hc
  have h := (Real.tendsto_sqrt_atTop.comp (scale_tendsto hg)).eventually_ge_atTop (1/c)
  filter_upwards [h, x_tendsto.eventually_ge_atTop 0] with n hn hx
  have hr : 1/c ≤ Real.sqrt (scale g n) := hn
  have hs : 0 < Real.sqrt (scale g n) := (one_div_pos.mpr hc).trans_le hr
  simp only [Real.norm_eq_abs, abs_of_nonneg hx, abs_of_nonneg (div_nonneg hx hs.le)]
  apply (div_le_iff₀ hs).mpr
  have ht : 1 ≤ c * Real.sqrt (scale g n) := by
    simpa only [mul_comm c] using (div_le_iff₀ hc).mp hr
  nlinarith [mul_le_mul_of_nonneg_left ht hx]

theorem charge_factor {g : ℕ → ℝ} (hg : Tendsto g atTop atTop) :
    ∀ᶠ n in atTop, 1 + Real.exp (2 * scale g n) * Real.sqrt (scale g n) ≤ 3 * g n := by
  filter_upwards [scale_range hg, hg.eventually_ge_atTop 1] with n hn hg1
  set t := scale g n
  have ht : 4 ≤ t := hn.1
  have ht0 : 0 ≤ t := by linarith
  have hs : Real.sqrt t ≤ 1 + 2*t := by
    nlinarith [Real.sq_sqrt ht0, sq_nonneg (Real.sqrt t - 1)]
  have he : Real.sqrt t ≤ Real.exp (2*t) := hs.trans (by linarith [Real.add_one_le_exp (2*t)])
  have hlog : t ≤ Real.log (1 + g n) / 4 := min_le_right _ _
  have hexp : Real.exp (4*t) ≤ 1 + g n := by
    have hu : 0 < 1 + g n := by linarith
    rw [←Real.exp_log hu]
    apply Real.exp_le_exp.mpr
    linarith
  have hsq : Real.exp (2*t) * Real.sqrt t ≤ Real.exp (4*t) := by
    calc
      _ ≤ Real.exp (2*t) * Real.exp (2*t) := mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  linarith

theorem queries_bigO {g : ℕ → ℝ} (hg : Tendsto g atTop atTop) :
    (fun n : ℕ => (n : ℝ) * (x n)^3 * (1 + Real.exp (2 * scale g n) * Real.sqrt (scale g n)))
       =O[atTop] (fun n : ℕ => (n : ℝ) * (x n)^3 * g n) := by
  refine isBigO_iff.mpr ⟨3, ?_⟩
  filter_upwards [charge_factor hg, hg.eventually_ge_atTop 0,
      x_tendsto.eventually_ge_atTop 0] with n hq hg0 hx
  simp only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (n:ℝ) * (x n)^3 * g n by positivity),
    abs_of_nonneg (show 0 ≤ (n:ℝ) * (x n)^3 *
      (1 + Real.exp (2 * scale g n) * Real.sqrt (scale g n)) by positivity)]
  calc
    _ ≤ (n:ℝ) * (x n)^3 * (3 * g n) := mul_le_mul_of_nonneg_left hq (by positivity)
    _ = _ := by ring

#print axioms scale_tendsto
#print axioms scale_range
#print axioms batches_littleO
#print axioms charge_factor
#print axioms queries_bigO
end
end Capped.Asymptotic
