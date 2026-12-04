import SamplingSeparation

/-! Hinge estimates on signed combinations of finitely many opponent
vertices imply simultaneous representation in the corresponding payoff
seminorm. The sampled labels may repeat. All deterministic implications
hold for every dominated subdistribution chosen after observing the sample. -/

namespace Paper01.GapRad
open Finset Paper01.DenseSampling

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] [Nonempty K]

/-- Evaluate the uniform one-sided hinge bound at the sample maximum.
The empirical hinge then vanishes. The source weights can be chosen
after seeing all the draws. -/
theorem scalar_hinge_support (p u f : J → ℝ) (sample : K → J) (D ρ : ℝ)
    (hD : 0 ≤ D) (hu : ∀ j, 0 ≤ u j) (dom : ∀ j, u j ≤ D * p j)
    (hf : ∀ j, |f j| ≤ 1)
    (bound : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      (∑ j, p j * max (f j - t) 0) ≤
        (∑ a, max (f (sample a) - t) 0) / (Fintype.card K : ℝ) + ρ) :
    ∃ a, (∑ j, u j * f j) ≤ (∑ j, u j) * f (sample a) + D * ρ := by
  classical
  obtain ⟨a, _, hmax⟩ := exists_max_image univ (fun k => f (sample k)) univ_nonempty
  let t := f (sample a)
  have emp (k : K) : max (f (sample k) - t) 0 = 0 :=
    max_eq_right (sub_nonpos.mpr (hmax k (mem_univ _)))
  have pop : (∑ j, p j * max (f j - t) 0) ≤ ρ := by
    simpa only [emp, sum_const_zero, zero_div, zero_add] using
      bound t (abs_le.mp (hf (sample a)))
  have one (j : J) : u j * f j ≤ u j * t + D * (p j * max (f j - t) 0) := by
    have h₁ := mul_le_mul_of_nonneg_left (le_max_left (f j - t) 0) (hu j)
    have h₂ := mul_le_mul_of_nonneg_right (dom j) (le_max_right (f j - t) 0)
    linarith only [h₁.trans h₂] -- normalize the two products
  refine ⟨a, ?_⟩
  change _ ≤ (∑ j, u j) * t + D * ρ
  calc
    _ ≤ ∑ j, (u j * t + D * (p j * max (f j - t) 0)) := sum_le_sum fun j _ => one j
    _ = (∑ j, u j) * t + D * (∑ j, p j * max (f j - t) 0) := by
      rw [sum_add_distrib, sum_mul, mul_sum]
    _ ≤ _ := by gcongr

/-- For a finite list of opponent vertices, a uniform hinge event yields
one nonnegative vector on the sample, with the correct mass, fitting all
vertices simultaneously. Take the signed convex hull of the vertices
when bounding the hypothesis. -/
theorem weights_of_hinge_event (A : I → J → ℝ) (p : J → ℝ) (sample : K → J)
    (D ρ : ℝ) (hD : 0 ≤ D) (hρ : 0 ≤ ρ)
    (hA : ∀ i j, |A i j| ≤ 1)
    (event : ∀ z : I → ℝ, (∑ i, |z i|) ≤ 1 → ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      (∑ j, p j * max (dot z (fun i => A i j) - t) 0) ≤
        (∑ a, max (dot z (fun i => A i (sample a)) - t) 0) /
          (Fintype.card K : ℝ) + ρ) :
    ∀ u : J → ℝ, (∀ j, 0 ≤ u j ∧ u j ≤ D * p j) →
    ∃ w : K → ℝ, (∀ a, 0 ≤ w a) ∧ (∑ a, w a) = ∑ j, u j ∧
      ∀ i, |(∑ j, u j * A i j) - ∑ a, w a * A i (sample a)| ≤ D * ρ := by
  classical
  intro u hu
  let m := ∑ j, u j
  let target (i : I) := ∑ j, u j * A i j
  let col (a : K) (i : I) := m * A i (sample a)
  have dual (z : I → ℝ) (hz : (∑ i, |z i|) ≤ 1) :
      ∃ a, dot z target ≤ dot z (col a) + D * ρ := by
    let f (j : J) := dot z (fun i => A i j)
    have bound (j : J) : |f j| ≤ 1 := by
      calc
        _ ≤ ∑ i, |z i * A i j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, |z i| := sum_le_sum fun i _ => by
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (hA i j)
        _ ≤ _ := hz
    obtain ⟨a, ha⟩ := scalar_hinge_support p u f sample D ρ hD
      (fun j => (hu j).1) (fun j => (hu j).2) bound (event z hz)
    have target_eq : dot z target = ∑ j, u j * f j := by
      simp only [dot, target, f, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
    have col_eq : dot z (col a) = m * f (sample a) := by
      simp only [dot, col, f, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    exact ⟨a, by rwa [target_eq, col_eq]⟩
  obtain ⟨w, hw, mass, err⟩ := weights_of_dual_tests col target (D * ρ) (mul_nonneg hD hρ) dual
  have hm : 0 ≤ m := sum_nonneg fun j _ => (hu j).1
  refine ⟨fun a => m * w a, fun a => mul_nonneg hm (hw a), ?_, fun i => ?_⟩
  · rw [←mul_sum, mass, mul_one]
  · convert err i using 2
    dsimp [col, target]
    congr 1
    exact sum_congr rfl fun a _ => by ring

#print axioms weights_of_hinge_event
end Paper01.GapRad
