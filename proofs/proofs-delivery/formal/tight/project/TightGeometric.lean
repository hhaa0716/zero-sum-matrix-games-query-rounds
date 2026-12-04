import TightParams

namespace Paper01.TightGeometric
noncomputable section

/-- Geometric tail for one of the finitely capped choices. -/
theorem fail_exp {H : ℝ} (hH : 1 ≤ H) (d : ℕ) :
    (1-1/H)^d ≤ Real.exp (-(d:ℝ)/H) := by
  have h0 : 0 < H := by linarith
  have hcut : 1 / H ≤ 1 := (div_le_iff₀ h0).mpr (by linarith)
  have hstep : 1-1/H ≤ Real.exp (-1/H) := by
    rw [neg_div]
    linarith only [Real.add_one_le_exp (-(1/H))]
  calc
    _ ≤ (Real.exp (-1/H))^d := pow_le_pow_left₀ (by linarith) hstep _
    _ = Real.exp (-(d:ℝ)/H) := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- One side and one microstep of either schedule. -/
theorem fail_log {H : ℝ} (hH : 1 ≤ H) {T d : ℕ} (hT : 0 < T)
    (hd : H * Real.log (48*(T:ℝ)) ≤ (d:ℝ)) :
    (1-1/H)^d ≤ 1 / (48*(T:ℝ)) := by
  have h0 : 0 < H := by linarith
  have hTp : 0 < 48*(T:ℝ) := by positivity
  have hlog : Real.log (48*(T:ℝ)) ≤ (d:ℝ)/H :=
    (le_div_iff₀ h0).mpr (by simpa only [mul_comm] using hd)
  calc
    _ ≤ _ := fail_exp hH d
    _ ≤ Real.exp (-Real.log (48*(T:ℝ))) := Real.exp_le_exp.mpr (by rw [neg_div]; exact neg_le_neg hlog)
    _ = 1 / (48*(T:ℝ)) := by rw [Real.exp_neg,Real.exp_log hTp,one_div]

theorem fail_linear {H : ℝ} (hH : 1 ≤ H) {T d : ℕ} (hT : 0 < T)
    (hd : 48*(T:ℝ)*H ≤ (d:ℝ)) : (1-1/H)^d ≤ 1 / (48*(T:ℝ)) := by
  apply fail_log hH hT
  have h := mul_le_mul_of_nonneg_right (Real.log_le_self (show 0≤48*(T:ℝ) by positivity))
    (show 0≤H by linarith)
  linarith only [h, hd]

#print axioms fail_log
#print axioms fail_linear
end
end Paper01.TightGeometric
