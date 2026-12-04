import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace Paper01.DensePotential

open Finset

/-- The grid runs from 1 to a point at most b. A heavy coordinate has at least
m-4 dyadic hinges strictly above both the old coordinate and b, and at most q/2. -/
theorem dyadic_threshold_count {L m : ℕ} {p q b : ℝ}
    (hp : 0 ≤ p) (hb : 0 < b) (hq : q ≤ 1) (hgrid : (2:ℝ)⁻¹ ^ L ≤ b)
    (hm : 4 ≤ m) (hheavy : (2:ℝ)^m * ((p+b)/2) < q) :
    m - 4 ≤ ((Finset.range (L+1)).filter (fun h =>
      max p b < (2:ℝ)⁻¹ ^ h ∧ (2:ℝ)⁻¹ ^ h ≤ q/2)).card := by
  classical
  have hadd : 0 ≤ (p+b)/2 := by linarith
  have hpow : (2:ℝ)^4 ≤ 2^m := pow_le_pow_right₀ (by norm_num) hm
  have hbq : b ≤ q/2 := by
    have hh := mul_le_mul_of_nonneg_right hpow hadd
    norm_num at hh
    linarith
  have hex : ∃ h : ℕ, (2:ℝ)⁻¹ ^ h ≤ q/2 := ⟨L, hgrid.trans hbq⟩
  let a := Nat.find hex
  have ha : (2:ℝ)⁻¹ ^ a ≤ q/2 := Nat.find_spec hex
  have hapos : 0 < a := by
    by_contra! hh
    have hz : a = 0 := by omega
    rw [hz, pow_zero] at ha
    linarith
  have haprev : q/2 < (2:ℝ)⁻¹ ^ (a-1) := by
    apply lt_of_not_ge
    exact Nat.find_min hex (show a-1<a by omega)
  have hquarter : q/4 < (2:ℝ)⁻¹ ^ a := by
    have heq : a = (a-1)+1 := by omega
    conv_rhs => rw [heq, pow_succ]
    linarith
  have hsubset : Finset.Ico a (a+(m-4)) ⊆ (Finset.range (L+1)).filter
      (fun h => max p b < (2:ℝ)⁻¹ ^ h ∧ (2:ℝ)⁻¹ ^ h ≤ q/2) := by
    intro h hmem
    obtain ⟨hal, hhi⟩ := Finset.mem_Ico.mp hmem
    let r := h-a
    have hform : h = a+r := by dsimp [r]; omega
    have hr : r+3 ≤ m := by dsimp [r]; omega
    have hpowR : (2:ℝ)^(r+3) ≤ 2^m := pow_le_pow_right₀ (by norm_num) hr
    have hlower := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hpowR hadd) hheavy
    rw [pow_add] at hlower
    norm_num at hlower
    have hposR : (0:ℝ) < 2^r := by positivity
    have hmax : max p b ≤ p+b := max_le (by linarith) (by linarith)
    have hcoord : max p b < (2:ℝ)⁻¹ ^ h := by
      rw [hform, pow_add, inv_pow (2:ℝ) r, ← div_eq_mul_inv, lt_div_iff₀ hposR]
      have hmR := mul_le_mul_of_nonneg_right hmax hposR.le
      nlinarith
    have hanti {i j : ℕ} (hij : i ≤ j) : (2:ℝ)⁻¹ ^ j ≤ (2:ℝ)⁻¹ ^ i :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hij
    have hindex : h < L+1 := by
      by_contra! hnot
      have hl := hanti (show L ≤ h by omega)
      exact (not_lt_of_ge ((hl.trans hgrid).trans (le_max_right p b))) hcoord
    exact mem_filter.mpr ⟨mem_range.mpr hindex, hcoord, (hanti hal).trans ha⟩
  have hc := card_le_card hsubset
  simpa using hc

#print axioms dyadic_threshold_count

end Paper01.DensePotential
