import FrontGeneral

/-! A single letter per segment gives the square-root obstruction for every
strictly subquadratic exponent, with a constant uniform in the exponent. -/
namespace Paper01.FrontSingleLayer
noncomputable section

theorem parameters {s : ℝ} (hs : 0<s) (hs8 : s≤1/8) :
    ∃ h : ℕ, 0<h ∧ s < 1/(2*(h:ℝ)*((h:ℝ)*1+1)) ∧
      1/(8*Real.sqrt s) ≤ (h:ℝ) := by
  let z := 1/Real.sqrt (8*s)
  have rad : 0 < Real.sqrt (8*s) := Real.sqrt_pos.mpr (by positivity)
  have sq : (Real.sqrt (8*s))^2 = 8*s := Real.sq_sqrt (by positivity)
  have z1 : 1 ≤ z := by
    apply (le_div_iff₀ rad).mpr
    nlinarith only [sq, hs8, rad]
  let h := ⌊z⌋₊
  have hh : 1 ≤ h := Nat.le_floor (by simpa using z1)
  have hf : (h:ℝ) ≤ z := Nat.floor_le (by linarith)
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast hh
  have zupper : z < 2*(h:ℝ) := by linarith only [Nat.lt_floor_add_one z, h1]
  have budget : (h:ℝ) * Real.sqrt (8*s) ≤ 1 := (le_div_iff₀ rad).mp hf
  have bound := mul_self_le_mul_self (show (0:ℝ) ≤ h*Real.sqrt (8*s) by positivity) budget
  have bs : (h:ℝ)^2 * (8*s) ≤ 1 := by
    rw [← sq]
    nlinarith only [bound]
  have hs' : s < 1/(2*(h:ℝ)*((h:ℝ)*1+1)) := by
    apply (lt_div_iff₀ (by positivity)).mpr
    have z' := mul_nonneg (sub_nonneg.mpr h1) (mul_nonneg (Nat.cast_nonneg h) hs.le)
    nlinarith only [bs,z']
  have root : Real.sqrt (8*s) ≤ 4*Real.sqrt s := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 8)]
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg s)
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have target : 1/(8*Real.sqrt s) ≤ (h:ℝ) := by
    apply (div_le_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.mpr hs))).mpr
    have b := (div_lt_iff₀ rad).mp zupper
    have c := mul_le_mul_of_nonneg_left root (show (0:ℝ)≤2*h by positivity)
    linarith only [b,c]
  exact ⟨h, hh, hs', target⟩

theorem comparison {a s : ℝ} (ha : 1/8 ≤ a) (hs : 0<s) :
    1/(24*Real.sqrt (s*max a s)) ≤ 1/(8*Real.sqrt s) := by
  have hr : (1/3:ℝ) ≤ Real.sqrt (max a s) := by
    apply (Real.le_sqrt (by norm_num) (by linarith only [ha, le_max_left a s])).mpr
    linarith only [ha, le_max_left a s]
  apply one_div_le_one_div_of_le (mul_pos (by norm_num) (Real.sqrt_pos.mpr hs))
  rw [Real.sqrt_mul hs.le]
  have hnon := mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg s)
  nlinarith only [hnon]

end
end Paper01.FrontSingleLayer
