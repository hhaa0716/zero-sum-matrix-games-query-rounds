import FrontGeneral

namespace Paper01.DiagonalBudgetArithmetic

/-- The loss from simulating the smaller binary board is constant even with
changing parameters, provided the padded and native sizes are comparable. -/
theorem normalize {n D L m : ℕ} {x q : ℝ}
    (hD : (D : ℝ) ≤ x) (fit : (n : ℝ) ≤ 3 * D * (m : ℝ)^L)
    (large : x^9 / 2 ≤ (m : ℝ))
    (lower : (m : ℝ)^L * m / 288 ≤ q) :
    (n : ℝ) * x^8 / 1728 ≤ q := by
  have fit' : (n : ℝ) ≤ 3 * x * (m : ℝ)^L := by
    exact fit.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  calc
    (n : ℝ) * x^8 / 1728 ≤ (3 * x * (m : ℝ)^L) * x^8 / 1728 := by
      gcongr
    _ = (m : ℝ)^L * (x^9/2) / 288 := by ring
    _ ≤ (m : ℝ)^L * m / 288 := by gcongr
    _ ≤ q := lower

#print axioms normalize
end Paper01.DiagonalBudgetArithmetic
