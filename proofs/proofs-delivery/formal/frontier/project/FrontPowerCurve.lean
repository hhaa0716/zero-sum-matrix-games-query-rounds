import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Reading the interpolation law on polynomial accuracy--budget curves. -/
namespace Paper01.FrontPowerCurve

theorem multiplier {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (γ : ℝ) :
    1 / Real.sqrt (s * max (s ^ γ) s) = s ^ (-((1 + min γ 1) / 2)) := by
  have largest : max (s ^ γ) s = s ^ min γ 1 := by
    by_cases hγ : γ ≤ 1
    · rw [min_eq_left hγ, max_eq_left]
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hs hs1 hγ
    · rw [min_eq_right (le_of_not_ge hγ), Real.rpow_one, max_eq_right]
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hs hs1 (le_of_not_ge hγ)
  have prod : s * s ^ min γ 1 = s ^ (1 + min γ 1) := by
    rw [Real.rpow_add hs, Real.rpow_one]
  rw [largest, prod, Real.sqrt_eq_rpow, ←Real.rpow_mul hs.le,
    Real.rpow_neg hs.le, one_div]
  congr 2
  ring

end Paper01.FrontPowerCurve
