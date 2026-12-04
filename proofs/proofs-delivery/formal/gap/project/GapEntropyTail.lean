import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Paper01.GapEntropyTail

open Finset Real
open scoped BigOperators
noncomputable section

/-- Scalar relative entropy, with the linear correction included.  We use it
only on pairs for which a zero denominator has a zero numerator. -/
def term (q p : ℝ) : ℝ := q * log (q / p) - q + p

theorem term_nonneg {q p : ℝ} (hq : 0 ≤ q) (hp : 0 ≤ p)
    (hs : p = 0 → q = 0) : 0 ≤ term q p := by
  rcases eq_or_lt_of_le hp with h | h
  · have hp0 : p = 0 := h.symm
    simp [term, hp0, hs hp0]
  · have h1 := mul_le_mul_of_nonneg_left (self_sub_one_le_mul_log (div_nonneg hq hp)) hp
    have h2 : p * (q / p) = q := by field_simp
    rw [mul_sub, mul_one, h2, ← mul_assoc, h2] at h1
    unfold term
    linarith

theorem scalar_tail_le {q p t : ℝ} (hq : 0 ≤ q) (hp : 0 ≤ p)
    (hs : p = 0 → q = 0) (ht : 1 ≤ t) :
    (t - 1) * max (q - exp t * p) 0 ≤ term q p := by
  by_cases hqp : q ≤ exp t * p
  · rw [max_eq_right (sub_nonpos.mpr hqp), mul_zero]
    exact term_nonneg hq hp hs
  · have hp' : 0 < p := by
      rcases eq_or_lt_of_le hp with h | h
      · have hz := hs h.symm
        simp [← h, hz] at hqp
      · exact h
    have hratio : exp t ≤ q / p := (le_div_iff₀ hp').mpr (le_of_not_ge hqp)
    have hlog := log_le_log (exp_pos t) hratio
    rw [log_exp] at hlog
    rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge hqp))]
    unfold term
    nlinarith [mul_le_mul_of_nonneg_left hlog hq,
      mul_nonneg (sub_nonneg.mpr ht) (mul_nonneg (le_of_lt (exp_pos t)) hp)]

variable {ι : Type*} [Fintype ι]

theorem total_tail_le (q p : ι → ℝ) (hq : ∀ i, 0 ≤ q i) (hp : ∀ i, 0 ≤ p i)
    (hs : ∀ i, p i = 0 → q i = 0) {t : ℝ} (ht : 1 ≤ t) :
    (t - 1) * ∑ i, max (q i - exp t * p i) 0 ≤ ∑ i, term (q i) (p i) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => scalar_tail_le (hq i) (hp i) (hs i) ht

theorem sum_term_eq (q p : ι → ℝ) (h : ∑ i, q i = ∑ i, p i) :
    ∑ i, term (q i) (p i) = ∑ i, q i * log (q i / p i) := by
  simp only [term, Finset.sum_add_distrib, Finset.sum_sub_distrib, h, sub_add_cancel]

theorem entropy_bounds (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i) (h1 : ∑ i, q i = 1) :
    -log (Fintype.card ι : ℝ) ≤ ∑ i, q i * log (q i) ∧
      ∑ i, q i * log (q i) ≤ 0 := by
  classical
  have hcard : 0 < (Fintype.card ι : ℝ) := by
    by_contra! hn
    have hn0 : Fintype.card ι = 0 := by exact_mod_cast (le_antisymm hn (Nat.cast_nonneg _))
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hn0
    simp at h1
  let u : ℝ := (Fintype.card ι : ℝ)⁻¹
  have hu : 0 < u := inv_pos.mpr hcard
  have hu1 : ∑ _ : ι, u = 1 := by simp [u, hcard.ne']
  have hlo : 0 ≤ ∑ i, term (q i) u := Finset.sum_nonneg fun i _ =>
    term_nonneg (hq i) hu.le (by simp [hu.ne'])
  rw [sum_term_eq q (fun _ => u) (h1.trans hu1.symm)] at hlo
  have hlog (i : ι) : q i * log (q i / u) = q i * log (q i) - q i * log u := by
    by_cases hz : q i = 0
    · simp [hz]
    · rw [log_div hz hu.ne', mul_sub]
  simp_rw [hlog] at hlo
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul] at hlo
  have hlogu : log u = -log (Fintype.card ι : ℝ) := log_inv _
  refine ⟨by linarith, Finset.sum_nonpos fun i _ => ?_⟩
  apply mul_log_nonpos (hq i)
  rw [← h1]
  exact Finset.single_le_sum (fun j _ => hq j) (Finset.mem_univ i)

end
end Paper01.GapEntropyTail
