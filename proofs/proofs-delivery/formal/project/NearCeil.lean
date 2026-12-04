import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Precise integer choices for the two precision conventions and the
batch–query exponent tradeoff in Section 10. -/
namespace Paper01.Near.Ceil

noncomputable def forPrecision (t : ℝ) : ℕ := ⌈1/t⌉₊ - 1
def forBatches (R : ℕ) : ℕ := R/2+1

/-- Apply at t=s for full gap / value error s/2, and at t=2s for
ordinary individual regret / value error s. The strict inequality also
holds at reciprocals of integers. -/
theorem precision {t : ℝ} (ht : 0 < t) (hhalf : t < 1/2) :
    2 ≤ forPrecision t ∧ (forPrecision t:ℝ)*t < 1 ∧
    2*forPrecision t = 2*⌈1/t⌉₊-2 ∧ 2/t-2 ≤ 2*(forPrecision t:ℝ) := by
  have hinv : (2:ℝ) < 1/t := (lt_div_iff₀ ht).2 (by linarith)
  have hceil : 2 < ⌈1/t⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast hinv)
  have heq : forPrecision t + 1 = ⌈1/t⌉₊ := by unfold forPrecision; omega
  have hr : forPrecision t < ⌈1/t⌉₊ := by omega
  have hraw : (forPrecision t:ℝ) < 1/t := Nat.lt_ceil.mp hr
  have hcast : (forPrecision t:ℝ)+1 = (⌈1/t⌉₊:ℝ) := by exact_mod_cast heq
  have hlow := Nat.le_ceil (1/t)
  refine ⟨by omega, (lt_div_iff₀ ht).1 hraw, by omega, ?_⟩
  rw [show (2:ℝ)/t = 2*(1/t) by ring]
  linarith

theorem batches {R : ℕ} (hR : 2 ≤ R) :
    2 ≤ forBatches R ∧ R ≤ 2*forBatches R-1 := by
  unfold forBatches
  omega

theorem forBatches_real (R : ℕ) : (forBatches R:ℝ) ≤ (R:ℝ)/2+1 := by
  have hi : 2 * (R/2) ≤ R := by omega
  have hr : 2*((R/2:ℕ):ℝ) ≤ R := by exact_mod_cast hi
  unfold forBatches
  push_cast
  linarith

/-- A uniform threshold witnesses "sufficiently small fixed s" for every
fixed C. The exponent increment is at least sqrt(s)/(C/2+1). -/
theorem sqrt_batches {C : ℝ} (hC : 0 < C) :
    ∃ s₀ > 0, ∀ s : ℝ, 0 < s → s < s₀ →
      let R := ⌊C/Real.sqrt s⌋₊
      let r := forBatches R
      2 ≤ R ∧ 2 ≤ r ∧ R ≤ 2*r-1 ∧ (r:ℝ)*s < 1 ∧
      Real.sqrt s/(C/2+1) ≤ 1/(r:ℝ) := by
  let d := C/2+1
  have hd : 0 < d := by dsimp [d]; linarith
  let bound := min 1 (min (C/2) (1/d))
  have hbound : 0 < bound := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  refine ⟨bound^2, by positivity, ?_⟩
  intro s hs hs'
  let u := Real.sqrt s
  let R := ⌊C/u⌋₊
  let r := forBatches R
  have hu : 0 < u := Real.sqrt_pos.mpr hs
  have hsq : u^2 = s := Real.sq_sqrt hs.le
  have hsmall : u < bound := (sq_lt_sq₀ hu.le hbound.le).1 (hsq.trans_lt hs')
  have hu1 : u ≤ 1 := hsmall.le.trans (min_le_left ..)
  have huC : u ≤ C/2 := hsmall.le.trans ((min_le_right ..).trans (min_le_left ..))
  have hud : u < 1/d := hsmall.trans_le ((min_le_right ..).trans (min_le_right ..))
  have hR : 2 ≤ R := (Nat.le_floor_iff (div_nonneg hC.le hu.le)).2
    ((le_div_iff₀ hu).2 (by push_cast; linarith))
  have hr := batches hR
  have hraw : (R:ℝ) ≤ C/u := Nat.floor_le (by positivity)
  have hprod : (r:ℝ)*u ≤ d := by
    calc
      _ ≤ ((R:ℝ)/2+1)*u := mul_le_mul_of_nonneg_right (forBatches_real R) hu.le
      _ ≤ (C/u/2+1)*u := mul_le_mul_of_nonneg_right (by linarith) hu.le
      _ = C/2+u := by field_simp
      _ ≤ d := by dsimp [d]; linarith
  have hprod' : (r:ℝ)*s < 1 := by
    calc
      _ = ((r:ℝ)*u)*u := by rw [← hsq]; ring
      _ ≤ d*u := mul_le_mul_of_nonneg_right hprod hu.le
      _ < 1 := by simpa [mul_comm] using (lt_div_iff₀ hd).1 hud
  have hrpos : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by dsimp [r]; omega)
  have hexp : u/d ≤ 1/(r:ℝ) := (div_le_div_iff₀ hd hrpos).2 (by simpa [mul_comm] using hprod)
  exact ⟨hR,hr.1,hr.2,hprod',hexp⟩

#print axioms precision
#print axioms sqrt_batches

/-- Integer and exponent instances printed in the summary and on p. 13. -/
theorem examples_at_one_percent :
    2*forPrecision (1/100) = 198 ∧ 2*forPrecision (2/100) = 98 ∧
    1 + 1/(forBatches 19:ℝ) = 11/10 ∧ 1 + 1/(forBatches 197:ℝ) = 100/99 := by
  norm_num [forPrecision,forBatches]

end Paper01.Near.Ceil
