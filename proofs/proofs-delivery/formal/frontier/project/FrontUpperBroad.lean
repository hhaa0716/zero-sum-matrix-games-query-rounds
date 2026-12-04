import FrontUpperMain

/-! One fixed exponent-one-eighth algorithm witnesses the upper bound
throughout the larger-budget, subquadratic regime. -/
namespace Paper01.FrontUpperBroad
open BinaryReduction.WholeWindow

theorem rounds_le (s : ℝ) (hs : 0<s) (hs1 : s≤1) :
    (FrontGridRate.rounds (1/8) s : ℝ) ≤ 2322/Real.sqrt s := by
  have h := FrontGridRate.rounds_le (a:=1/8) (by norm_num) (by norm_num) hs hs1
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤1/8)] at h
  have h8 : (1:ℝ)/3 ≤ Real.sqrt (1/8) :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hr := Real.sqrt_pos.mpr hs
  apply h.trans
  apply (div_le_div_iff₀ (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hr) hr).mpr
  nlinarith only [mul_le_mul_of_nonneg_right h8 hr.le]

theorem feasible (t : Task) (a s : ℝ) (ha : 1/8≤a) (hs : 0<s) :
    FrontRates.Feasible.{0} t a s (FrontGridRate.rounds (1/8) s) :=
  FrontRates.feasible_mono t ha (FrontUpperMain.feasible t (1/8) s (by norm_num) (by norm_num) hs)

theorem uniform (t : Task) (a s : ℝ) (ha : 1/8≤a) (hs : 0<s) (hs1 : s≤1) :
    ∃ R : ℕ, (R:ℝ) ≤ 2322/Real.sqrt s ∧ FrontRates.Feasible.{0} t a s R :=
  ⟨_, rounds_le s hs hs1, feasible t a s ha hs⟩

theorem frontier (t : Task) (a s : ℝ) (ha : 1/8≤a) (ha1 : a≤1)
    (hs : 0<s) (hs1 : s≤1) :
    ∃ R : ℕ, (R:ℝ) ≤ 2322/Real.sqrt (s*max a s) ∧ FrontRates.Feasible.{0} t a s R := by
  obtain ⟨R, cap, valid⟩ := uniform t a s ha hs hs1
  have hlo : 0 < max a s := hs.trans_le (le_max_right ..)
  have hhi : max a s ≤ 1 := max_le ha1 hs1
  refine ⟨R, cap.trans ?_, valid⟩
  apply div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (mul_pos hs hlo))
  apply Real.sqrt_le_sqrt
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hhi hs.le

#print axioms uniform
#print axioms frontier
end Paper01.FrontUpperBroad
