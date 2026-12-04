import FrontTwoRate
import FrontGrid

/-! A uniform schedule for parallel value thresholds, with no outer-stage sum. -/
namespace Paper01.FrontGridRate

open Upper.IntervalSolver FrontTwoRate FrontGrid
noncomputable section

def intervals (s : ℝ) : ℕ := ⌈2/s⌉₊
def rounds (a s : ℝ) : ℕ := 2 * inner a (s/4)

theorem intervals_pos {s : ℝ} (hs : 0<s) : 0 < intervals s :=
  Nat.ceil_pos.mpr (div_pos (by norm_num) hs)

theorem precision {s : ℝ} (hs : 0<s) : 1/(intervals s : ℝ) + 2*(s/4) ≤ s := by
  have hm : 0 < (intervals s : ℝ) := by exact_mod_cast intervals_pos hs
  have bound := (div_le_iff₀ hs).mp (show 2/s ≤ (intervals s:ℝ) from Nat.le_ceil _)
  have step : 1/(intervals s : ℝ) ≤ s/2 := (div_le_iff₀ hm).mpr (by linarith)
  linarith

theorem rounds_le {a s : ℝ} (ha : 0<a) (ha1 : a≤1) (hs : 0<s) (hs1 : s≤1) :
    (rounds a s : ℝ) ≤ 774/Real.sqrt (a*s) := by
  have h : 0 < Real.sqrt (a*s) := Real.sqrt_pos.mpr (mul_pos ha hs)
  have h1 : Real.sqrt (a*s) ≤ 1 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by
    nlinarith [mul_le_mul_of_nonneg_left hs1 ha.le]⟩
  have dec : scale a (s/4) = Real.sqrt (a*s)/2 := by
    unfold scale
    rw [← mul_div_assoc, Real.sqrt_div (mul_nonneg ha.le hs.le)]
    rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  have eq : 193 / scale a (s/4) = 386 / Real.sqrt (a*s) := by rw [dec]; ring
  have capped := (Nat.ceil_lt_add_one (div_nonneg (by norm_num : (0:ℝ) ≤ 386) h.le)).le
  unfold rounds inner
  push_cast
  rw [eq]
  apply (le_div_iff₀ h).mpr
  have e := (mul_le_mul_of_nonneg_right capped h.le)
  have cancel : 386 / Real.sqrt (a*s) * Real.sqrt (a*s) = 386 := div_mul_cancel₀ _ h.ne'
  nlinarith only [e,h1,cancel]

theorem critical_rounds (k : ℕ) (hk : 1≤k) :
    (rounds (1/(k:ℝ)) (1/(k:ℝ)^2) : ℝ) ≤ 774*((k:ℝ)*Real.sqrt k) := by
  have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hk0 : 0 < (k:ℝ) := by linarith
  have h := rounds_le (one_div_pos.mpr hk0) ((div_le_iff₀ hk0).mpr (by linarith))
    (one_div_pos.mpr (sq_pos_of_pos hk0)) ((div_le_iff₀ (sq_pos_of_pos hk0)).mpr (by nlinarith))
  apply h.trans_eq
  rw [Real.sqrt_mul (by positivity), one_div, one_div, Real.sqrt_inv, Real.sqrt_inv, Real.sqrt_sq hk0.le]
  field_simp

/-- The predecessor and first column certificate at these actual grid
parameters jointly certify the requested full gap and value accuracy. -/
theorem finish_target {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    {A : I → J → ℝ} (bounded : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1) {s : ℝ} (hs : 0<s)
    (r : Fin (intervals s+1) → Reply I J)
    (ok : ∀ j, Good A ((j.val:ℝ)/intervals s) (s/4) (r j)) (x : Mix I) (y : Mix J) :
    let b := finish (intervals s) (s/4) r x y
    fullGap A b.row b.col ≤ s ∧ |midpoint b-gameValue A| ≤ s/2 :=
  finish_correct bounded (intervals_pos hs) (by positivity) (precision hs) r ok x y

end
end Paper01.FrontGridRate
