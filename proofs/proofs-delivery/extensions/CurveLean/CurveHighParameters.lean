import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! A one-letter hidden word with an alphabet of size comparable to n / x. -/
namespace Paper01.CurveHighParameters

theorem choose (n : ℕ) (x : ℝ) (hx : 64 ≤ x) (hn : 4*x^2 ≤ (n:ℝ)) :
    ∃ h m : ℕ, 0 < h ∧ 24 ≤ m ∧ 2*x ≤ (m:ℝ) ∧ (n:ℝ)/x ≤ m ∧
      Real.sqrt x/8 ≤ h ∧ 2*(h:ℝ)*(h+1) ≤ x/2 ∧ ((h+1)*m)*(2*h) ≤ n := by
  have xp : 0 < x := by linarith
  let r := Real.sqrt x
  have r0 : 0 ≤ r := Real.sqrt_nonneg x
  have r2 : r^2 = x := Real.sq_sqrt xp.le
  have r8 : 8 ≤ r := by nlinarith [sq_nonneg (r-8)]
  let h := ⌊r/4⌋₊
  let m := ⌊2*((n:ℝ)/x)⌋₊
  have hh : 0 < h := Nat.floor_pos.mpr (by linarith)
  have hu : (h:ℝ) ≤ r/4 := Nat.floor_le (by positivity)
  have hl : r/4 < (h:ℝ)+1 := Nat.lt_floor_add_one _
  have h0 : 0 ≤ (h:ℝ) := Nat.cast_nonneg _
  have hj : (h:ℝ)^2 ≤ (r/4)^2 := (sq_le_sq₀ h0 (by positivity)).2 hu
  have dim : 2*(h:ℝ)*(h+1) ≤ x/2 := by
    nlinarith [mul_nonneg r0 (sub_nonneg.mpr r8)]
  have ratio : 4*x ≤ (n:ℝ)/x := (le_div_iff₀ xp).mpr (by nlinarith only [hn])
  have mlo : 2*((n:ℝ)/x) < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have mu : (m:ℝ) ≤ 2*((n:ℝ)/x) := Nat.floor_le (by positivity)
  have ml : (n:ℝ)/x ≤ m := by linarith
  have m24 : 24 ≤ m := by exact_mod_cast (show (24:ℝ) ≤ m by linarith)
  have rm : (m:ℝ)*(x/2) ≤ n := by
    calc
      (m:ℝ)*(x/2) ≤ (2*((n:ℝ)/x))*(x/2) := mul_le_mul_of_nonneg_right mu (by positivity)
      _ = n := by field_simp
  have fit : (((h:ℝ)+1)*m)*(2*h) ≤ n := by
    calc
      _ = (m:ℝ)*(2*(h:ℝ)*(h+1)) := by ring
      _ ≤ (m:ℝ)*(x/2) := mul_le_mul_of_nonneg_left dim (Nat.cast_nonneg _)
      _ ≤ _ := rm
  refine ⟨h,m,hh,m24,by linarith,ml,?_,dim,?_⟩
  · change r/8 ≤ (h:ℝ)
    linarith
  · exact_mod_cast fit

#print axioms choose
end Paper01.CurveHighParameters
