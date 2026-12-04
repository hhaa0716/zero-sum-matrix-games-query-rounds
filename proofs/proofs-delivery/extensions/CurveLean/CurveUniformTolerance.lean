import CurveLiftTolerance

/-! A single physical dimension fixes the phase count for every accuracy
from the inverse-log endpoint up to one. -/
namespace Paper01.CurveRationalConfidence
noncomputable section

theorem uniform_tolerance {n : ℕ} (hx : 1 ≤ Real.log (n:ℝ)) {τ : ℝ}
    (hτ : 1 / Real.log (n:ℝ) ≤ τ) :
    (τ/2)/2 + 1/(CurveLiftTolerance.phases n : ℝ) ≤ τ/2 ∧
    τ/2 + 2/(CurveLiftTolerance.phases n : ℝ) ≤ τ := by
  have x_pos : 0 < Real.log (n:ℝ) := zero_lt_one.trans_le hx
  have τ_pos : 0 < τ := (one_div_pos.mpr x_pos).trans_le hτ
  have hd : 8 * Real.log (n:ℝ) ≤ (CurveLiftTolerance.phases n : ℝ) := Nat.le_ceil _
  have hstep : 1/(CurveLiftTolerance.phases n : ℝ) ≤ τ/8 := calc
    _ ≤ 1/(8*Real.log (n:ℝ)) := one_div_le_one_div_of_le (by positivity) hd
    _ = (1/Real.log (n:ℝ))/8 := by ring
    _ ≤ τ/8 := by linarith
  have two : 2/(CurveLiftTolerance.phases n : ℝ) =
      2*(1/(CurveLiftTolerance.phases n : ℝ)) := by ring
  rw [two]
  constructor <;> linarith

#print axioms uniform_tolerance
end
end Paper01.CurveRationalConfidence
