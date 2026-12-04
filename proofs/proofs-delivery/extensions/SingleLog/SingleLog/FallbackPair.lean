import Mathlib.Tactic

/-! Deterministic correction of a specialist step inside the visible rectangle.
The two factors in the unnormalised product measure are the active weights
before ticket rounding. -/
namespace Paper01.SingleLog.FallbackPair

open Finset
open scoped BigOperators

noncomputable section

private def gain {I : Type*} (active : Finset I) (w f : I → ℝ) (i : I) : ℝ :=
  ∑ a ∈ active, w a * (f a - f i)

private theorem gain_mean {I : Type*} (active : Finset I) (w f : I → ℝ) :
    ∑ i ∈ active, w i * gain active w f i = 0 := by
  simp only [gain, mul_sub, sum_sub_distrib, ← sum_mul]
  simp_rw [show ∀ i, w i * ((∑ a ∈ active, w a) * f i) =
      (∑ a ∈ active, w a) * (w i * f i) by intro i; ring]
  rw [← mul_sum]
  ring

/-- The total change in the two active potentials before multiplication
by the common learning rate. Sleeping weights do not change. -/
def gainPair {I J : Type*} (rows : Finset I) (cols : Finset J)
    (wr : I → ℝ) (wc : J → ℝ) (A : I → J → ℝ) (i : I) (j : J) : ℝ :=
  gain rows wr (fun a => A a j) i + gain cols wc (fun b => -A i b) j

/-- Its unnormalised product expectation is exactly zero. -/
theorem weighted_gain_zero {I J : Type*} (rows : Finset I) (cols : Finset J)
    (wr : I → ℝ) (wc : J → ℝ) (A : I → J → ℝ) :
    ∑ i ∈ rows, ∑ j ∈ cols, (wr i * wc j) * gainPair rows cols wr wc A i j = 0 := by
  unfold gainPair
  simp_rw [mul_add, sum_add_distrib]
  have hr : ∑ i ∈ rows, ∑ j ∈ cols, wr i * wc j * gain rows wr (fun a => A a j) i = 0 := by
    rw [sum_comm]
    simp_rw [show ∀ i j, wr i * wc j * gain rows wr (fun a => A a j) i =
        wc j * (wr i * gain rows wr (fun a => A a j) i) by intros; ring,
      ← mul_sum, gain_mean, mul_zero, sum_const_zero]
  have hc : ∑ i ∈ rows, ∑ j ∈ cols, wr i * wc j * gain cols wc (fun b => -A i b) j = 0 := by
    simp_rw [mul_assoc, ← mul_sum, gain_mean, mul_zero, sum_const_zero]
  rw [hr, hc, add_zero]

private theorem updated_mass {I : Type*} (active : Finset I) (w f : I → ℝ)
    (η : ℝ) (i : I) :
    ∑ a ∈ active, w a * (1 + η * (f a - f i)) =
      (∑ a ∈ active, w a) + η * gain active w f i := by
  simp_rw [show ∀ a, w a * (1 + η * (f a - f i)) = w a + η * (w a * (f a - f i))
    by intro a; ring]
  simp only [gain, sum_add_distrib, mul_sum]

/-- Some legal pair in the current visible rectangle keeps the explicit
post-update total potential at most its current value. -/
theorem exists_nonincreasing_pair {I J : Type*} (rows : Finset I) (cols : Finset J)
    (wr : I → ℝ) (wc : J → ℝ) (A : I → J → ℝ) (η passive : ℝ)
    (hr : rows.Nonempty) (hc : cols.Nonempty) (hη : 0 ≤ η)
    (hw : ∀ i ∈ rows, 0 < wr i) (hv : ∀ j ∈ cols, 0 < wc j) :
    ∃ i ∈ rows, ∃ j ∈ cols,
      passive + (∑ a ∈ rows, wr a * (1 + η * (A a j - A i j))) +
        (∑ b ∈ cols, wc b * (1 + η * (A i j - A i b))) ≤
      passive + (∑ a ∈ rows, wr a) + (∑ b ∈ cols, wc b) := by
  classical
  have hex : ∃ i ∈ rows, ∃ j ∈ cols, gainPair rows cols wr wc A i j ≤ 0 := by
    by_contra! h
    have pos : 0 < ∑ i ∈ rows, ∑ j ∈ cols, wr i * wc j * gainPair rows cols wr wc A i j :=
      sum_pos (fun i hi => sum_pos (fun j hj =>
        mul_pos (mul_pos (hw i hi) (hv j hj)) (h i hi j hj)) hc) hr
    rw [weighted_gain_zero] at pos
    exact lt_irrefl _ pos
  obtain ⟨i, hi, j, hj, h⟩ := hex
  refine ⟨i, hi, j, hj, ?_⟩
  have a := updated_mass rows wr (fun a => A a j) η i
  have b := updated_mass cols wc (fun b => -A i b) η j
  simp only [neg_sub_neg] at b
  unfold gainPair at h
  linarith [mul_nonpos_of_nonneg_of_nonpos hη h]

#print axioms weighted_gain_zero
#print axioms exists_nonincreasing_pair
end
end Paper01.SingleLog.FallbackPair
