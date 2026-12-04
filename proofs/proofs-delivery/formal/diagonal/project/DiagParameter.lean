import DiagParams
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! Uniform public-parameter estimates on the dimension--precision curve. -/
namespace Paper01.DiagParameter
open Filter DiagParams
noncomputable section

structure Bounds (n : ℕ) : Prop where
  big : 1 ≤ Real.log (L n)
  large : 1 ≤ L n
  apos : 0 < a n
  amax : a n ≤ 1/4
  cap : (n : ℝ) ^ a n = L n ^ (1/4 : ℝ)
  tol : 0 < delta n
  invtol : (delta n)⁻¹ ≤ 64 * L n
  mesh : (intervals n : ℝ) + 1 ≤ 4 * Real.sqrt (L n)
  iter : (steps n : ℝ) ≤ 1400 * L n / Real.sqrt (Real.log (L n))
  steps_lin : (steps n : ℝ) ≤ 1400 * L n

theorem at_dimension {n : ℕ} (hn : 0 < (n:ℝ)) (hx : 1 ≤ L n)
    (hlog : 1 ≤ Real.log (L n)) : Bounds n := by
  set x := L n with hxdef
  have xpos : 0 < x := by linarith
  have lpos : 0 < Real.log x := by linarith
  have rootx : 0 < Real.sqrt x := Real.sqrt_pos.2 xpos
  have rootl : 0 < Real.sqrt (Real.log x) := Real.sqrt_pos.2 lpos
  have sqx := Real.sq_sqrt xpos.le
  have sql := Real.sq_sqrt lpos.le
  have rx1 : 1 ≤ Real.sqrt x := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hx
  have rl1 : 1 ≤ Real.sqrt (Real.log x) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hlog
  have upperlog : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos xpos]
  have rl_le_x : Real.sqrt (Real.log x) ≤ x := by
    apply (Real.sqrt_le_left xpos.le).2
    nlinarith [mul_nonneg xpos.le (show 0 ≤ x-1 by linarith)]
  have ha : a n = Real.log x/(4*x) := rfl
  have he : e n = 1/x/4 := rfl
  have dt : delta n = 1/x/4/16 := rfl
  have denom : Real.sqrt (a n * e n) = Real.sqrt (Real.log x) / (4*x) := by
    have z : 0 ≤ Real.sqrt (Real.log x) / (4*x) := by positivity
    rw [← Real.sqrt_sq z]
    congr 1
    rw [ha, he, div_pow, sql]
    field_simp
  have realIter : 321 / Real.sqrt (a n * e n) = 1284 * x / Real.sqrt (Real.log x) := by
    rw [denom]
    field_simp
    ring
  have stepsEnd : (steps n : ℝ) ≤ 1400*x/Real.sqrt (Real.log x) := by
    unfold steps
    rw [realIter]
    have ceilB := (Nat.ceil_lt_add_one (show 0 ≤ 1284*x/Real.sqrt (Real.log x) by positivity)).le
    refine ceilB.trans ?_
    apply (le_div_iff₀ rootl).2
    field_simp
    nlinarith
  have intervalRaw : 2*coarse n/s n = 2*Real.sqrt x := by
    change 2*(1/Real.sqrt x)/(1/x) = _
    field_simp
    nlinarith
  refine ⟨hlog, hx, ?_, ?_, ?_, ?_, ?_, ?_, stepsEnd, ?_⟩
  · rw [ha]; positivity
  · rw [ha]
    apply (div_le_iff₀ (show 0<4*x by positivity)).2
    linarith
  · rw [Real.rpow_def_of_pos hn, Real.rpow_def_of_pos xpos, ha]
    change Real.exp (x*(Real.log x/(4*x))) = _
    congr 1
    field_simp
  · rw [dt]; positivity
  · rw [dt]
    field_simp
    linarith
  · unfold intervals
    rw [intervalRaw]
    have z := (Nat.ceil_lt_add_one (show 0 ≤ 2*Real.sqrt x by positivity)).le
    linarith
  · refine stepsEnd.trans ?_
    apply (div_le_iff₀ rootl).2
    nlinarith [mul_nonneg xpos.le (show 0 ≤ Real.sqrt (Real.log x)-1 by linarith)]

theorem bounds : ∀ᶠ n : ℕ in atTop, Bounds n := by
  have ltend : Tendsto (fun n : ℕ => L n) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have lltend := Real.tendsto_log_atTop.comp ltend
  filter_upwards [eventually_ge_atTop (1:ℕ), ltend.eventually_ge_atTop 1,
    lltend.eventually_ge_atTop 1] with n hn hx hz
  exact at_dimension (by exact_mod_cast (show 0 < n by omega)) hx hz

end
end Paper01.DiagParameter
