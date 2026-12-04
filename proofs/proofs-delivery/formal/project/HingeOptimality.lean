import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Paper01.Upper

/-- The right directional slope of the hinge `max (x - θ) 0` at `p`, towards `q`. -/
noncomputable def hingeSlope (p q θ : ℝ) : ℝ :=
  if θ < p then q - p else if p = θ then max (q - p) 0 else 0

/-- A scalar hinge is exactly affine on a sufficiently short initial ray. -/
theorem hinge_initial_ray (p q θ : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 ≤ t → t ≤ r →
      max (p + t * (q - p) - θ) 0 = max (p - θ) 0 + t * hingeSlope p q θ := by
  have hpos : 0 < |q - p| + 1 := by positivity
  rcases lt_trichotomy θ p with h | h | h
  · refine ⟨(p - θ) / (|q - p| + 1), div_pos (sub_pos.mpr h) hpos, ?_⟩
    intro t ht hr
    have hb := (le_div_iff₀ hpos).mp hr
    have ha := mul_le_mul_of_nonneg_left (neg_abs_le (q - p)) ht
    have hx : 0 ≤ p + t * (q - p) - θ := by nlinarith
    simp only [max_eq_left hx, max_eq_left (sub_nonneg.mpr h.le), hingeSlope, if_pos h]
    ring
  · subst θ
    refine ⟨1, zero_lt_one, ?_⟩
    intro t ht _
    have eq : p + t * (q-p) - p = t * (q-p) := by ring
    rw [eq]
    by_cases hd : 0 ≤ q - p
    · simp [hingeSlope, max_eq_left hd, max_eq_left (mul_nonneg ht hd)]
    · have hd' : q - p ≤ 0 := le_of_not_ge hd
      simp [hingeSlope, max_eq_right hd', max_eq_right (mul_nonpos_of_nonneg_of_nonpos ht hd')]
  · refine ⟨(θ - p) / (|q - p| + 1), div_pos (sub_pos.mpr h) hpos, ?_⟩
    intro t ht hr
    have hb := (le_div_iff₀ hpos).mp hr
    have ha := mul_le_mul_of_nonneg_left (le_abs_self (q - p)) ht
    have hx : p + t * (q - p) - θ ≤ 0 := by nlinarith
    simp [max_eq_right hx, max_eq_right (sub_nonpos.mpr h.le), hingeSlope, h.not_gt, h.ne]

/-- Finite intersections of the individual rays give one ray for the whole potential. -/
theorem hinge_sum_initial_ray {ι : Type*} (s : Finset ι) (p q θ : ι → ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 ≤ t → t ≤ r →
      (∑ i ∈ s, max (p i + t * (q i - p i) - θ i) 0) =
        (∑ i ∈ s, max (p i - θ i) 0) + t * ∑ i ∈ s, hingeSlope (p i) (q i) (θ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert i s hi ih =>
    rcases ih with ⟨r, hr, hsum⟩
    rcases hinge_initial_ray (p i) (q i) (θ i) with ⟨u, hu, hterm⟩
    refine ⟨min r u, lt_min hr hu, ?_⟩
    intro t ht htu
    simp only [Finset.sum_insert hi]
    rw [hterm t ht (htu.trans (min_le_right _ _)), hsum t ht (htu.trans (min_le_left _ _))]
    ring

/-- A minimizer on the segment to `q` has nonnegative aggregate right slope. -/
theorem hingeSlope_nonneg_of_min {ι : Type*} [Fintype ι] (p q θ : ι → ℝ)
    (hmin : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (∑ i, max (p i - θ i) 0) ≤ ∑ i, max (p i + t * (q i - p i) - θ i) 0) :
    0 ≤ ∑ i, hingeSlope (p i) (q i) (θ i) := by
  obtain ⟨r, hr, h⟩ := hinge_sum_initial_ray Finset.univ p q θ
  let t := min r 1
  have ht : 0 < t := lt_min hr zero_lt_one
  have hbound := hmin t ht.le (min_le_right _ _)
  rw [h t ht.le (min_le_left _ _)] at hbound
  have hprod : 0 ≤ t * ∑ i, hingeSlope (p i) (q i) (θ i) := by linarith
  exact nonneg_of_mul_nonneg_right hprod ht

#print axioms hingeSlope_nonneg_of_min

end Paper01.Upper
