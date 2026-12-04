import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

namespace Paper01.DiagSpeed
open Filter Real
noncomputable section

/-- A bound by log n / sqrt(log log n) beats every constant multiple of log n
    for all sufficiently large dimensions. -/
theorem eventually_beats (C : ℝ) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop,
      C * (Real.log n / Real.sqrt (Real.log (Real.log n))) < c * Real.log n := by
  have a := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have b := Real.tendsto_log_atTop.comp a
  filter_upwards [a.eventually_gt_atTop 0, b.eventually_gt_atTop ((C/c)^2 + 1)] with n hn hm
  change 0 < Real.log (n:ℝ) at hn
  change (C/c)^2 + 1 < Real.log (Real.log (n:ℝ)) at hm
  have hpos : 0 < Real.log (Real.log (n:ℝ)) := by nlinarith [sq_nonneg (C/c)]
  have hr := Real.sqrt_pos.mpr hpos
  have hs : C/c < Real.sqrt (Real.log (Real.log (n:ℝ))) := by
    apply lt_of_not_ge
    intro h
    have sq := mul_self_le_mul_self (le_of_lt hr) h
    nlinarith [Real.sq_sqrt hpos.le]
  have aux : C < c * Real.sqrt (Real.log (Real.log (n:ℝ))) := by
    simpa [mul_comm] using (div_lt_iff₀ hc).mp hs
  rw [← mul_div_assoc, div_lt_iff₀ hr]
  nlinarith only [mul_lt_mul_of_pos_right aux hn]

theorem little_o (R : ℕ → ℕ) (C : ℝ)
    (ub : ∀ᶠ n : ℕ in atTop, (R n : ℝ) ≤
      C * (Real.log n / Real.sqrt (Real.log (Real.log n)))) :
    ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop, (R n : ℝ) < c * Real.log n := by
  intro c hc
  filter_upwards [ub, eventually_beats C c hc] with n h₁ h₂
  exact h₁.trans_lt h₂

#print axioms little_o
end
end Paper01.DiagSpeed
