import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Integer gate counts for precision 1/x. Both counts vary with x. -/
namespace Paper01.DiagonalGateParameters
open Filter

private theorem floor_sandwich (t : ℝ) (ht : 1 ≤ t) :
    0 < ⌊t⌋₊ ∧ (⌊t⌋₊ : ℝ) ≤ t ∧ t ≤ 2*(⌊t⌋₊ : ℝ) := by
  have hp := Nat.floor_pos.mpr ht
  have one : 1 ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast hp
  exact ⟨hp, Nat.floor_le (by linarith), by linarith [Nat.lt_floor_add_one t]⟩

theorem choose (x : ℝ) (hy : 1 ≤ Real.log x) (hxy : 16 * Real.log x ≤ x) :
    ∃ h L : ℕ, 0 < h ∧ 0 < L ∧
      2 * (h:ℝ) * ((h:ℝ)*(L:ℝ)+1) < x ∧
      (L:ℝ) ≤ x/(16*Real.log x) ∧
      x/(64*Real.sqrt (Real.log x)) ≤ (h:ℝ)*(L:ℝ) := by
  let y := Real.log x
  let r := Real.sqrt y
  have hy1 : 1 ≤ y := hy
  have hy0 : 0 < y := by linarith
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = y := Real.sq_sqrt hy0.le
  have hr1 : 1 ≤ r := Real.le_sqrt_of_sq_le (by simpa using hy1)
  have hyr : r ≤ y := by nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hr1)]
  have hxy' : 16*y ≤ x := hxy
  have ht : 1 ≤ x/(16*y) := (le_div_iff₀ (by positivity)).2 (by linarith)
  let h := ⌊r⌋₊
  let L := ⌊x/(16*y)⌋₊
  obtain ⟨hh,hr,hhr⟩ := floor_sandwich r hr1
  obtain ⟨hL,hl,hl'⟩ := floor_sandwich (x/(16*y)) ht
  change 0 < h at hh
  change (h:ℝ) ≤ r at hr
  change r ≤ 2*(h:ℝ) at hhr
  change 0 < L at hL
  change (L:ℝ) ≤ x/(16*y) at hl
  change x/(16*y) ≤ 2*(L:ℝ) at hl'
  have hs : (h:ℝ)^2 ≤ y := (sq_le_sq₀ (by positivity) hr0).2 hr |>.trans_eq hr2
  have hU := (le_div_iff₀ (by positivity : 0 < 16*y)).mp hl
  have hD := (div_le_iff₀ (by positivity : 0 < 16*y)).mp hl'
  refine ⟨h,L,hh,hL,?_,hl,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) L)]
  · change x/(64*r) ≤ (h:ℝ)*(L:ℝ)
    apply (div_le_iff₀ (by positivity : 0 < 64*r)).2
    have yy : y ≤ 2*(h:ℝ)*r := by nlinarith [mul_le_mul_of_nonneg_right hhr hr0]
    nlinarith [mul_le_mul_of_nonneg_right yy (Nat.cast_nonneg (α:=ℝ) L)]

theorem eventual_hypotheses :
    ∀ᶠ x : ℝ in atTop, 1 ≤ Real.log x ∧ 16*Real.log x ≤ x := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop (0:ℝ),
    Real.isLittleO_log_id_atTop.bound (show (0:ℝ) < 1/16 by norm_num)] with x h1 h0 h
  have hn : 0 ≤ Real.log x := by linarith
  simp only [Real.norm_eq_abs, abs_of_nonneg hn, id_eq, abs_of_nonneg h0] at h
  exact ⟨h1, by linarith⟩

#print axioms choose
#print axioms eventual_hypotheses
end Paper01.DiagonalGateParameters
