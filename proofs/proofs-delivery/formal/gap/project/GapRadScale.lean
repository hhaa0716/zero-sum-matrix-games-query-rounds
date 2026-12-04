import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Convert a local-width estimate and a logarithmic failure exponent
into the per-layer radius used in the asymptotic resource bounds. -/
namespace Paper01.GapRad

theorem scale_radius {W U y k v D A B : ℝ}
    (hy : 0 ≤ y) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hW : W ≤ A * Real.sqrt y) (hv : v ≤ B * y)
    (upper : Real.sqrt 2 * (2 * A + Real.sqrt B) ≤ U) :
    D * (Real.sqrt (2 / k) * (2 * W + Real.sqrt v)) ≤
      U * D * Real.sqrt (y / k) := by
  have hv' : Real.sqrt v ≤ Real.sqrt B * Real.sqrt y := by
    rw [← Real.sqrt_mul hB]
    exact Real.sqrt_le_sqrt hv
  have hs : 2 * W + Real.sqrt v ≤ (2 * A + Real.sqrt B) * Real.sqrt y := by
    linarith only [hW, hv']
  have h := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg (2 / k))) hD
  refine h.trans ?_
  have ident : D * (Real.sqrt (2 / k) * ((2 * A + Real.sqrt B) * Real.sqrt y)) =
    (Real.sqrt 2 * (2 * A + Real.sqrt B)) * (D * Real.sqrt (y / k)) := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_div hy]
    ring
  rw [ident]
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_right upper (mul_nonneg hD (Real.sqrt_nonneg (y / k)))

#print axioms scale_radius
end Paper01.GapRad
