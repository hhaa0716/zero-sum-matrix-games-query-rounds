import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Probability accounting for the sparse algorithm in Section 7.
The minimization argument uses a genuine feasible finite perturbation.
At the threshold, equality belongs to the set of removed columns, but is
excluded from the mass charged to the round. -/

namespace Paper01.SparseMass

open Finset

variable {I : Type*} [DecidableEq I]

noncomputable def objective (F : Finset I) (τ : ℝ) (y : I → ℝ) : ℝ :=
  ∑ j ∈ F, max (y j - τ) 0

noncomputable def removed (F : Finset I) (τ : ℝ) (y : I → ℝ) : Finset I :=
  F.filter (fun j => τ ≤ y j)

noncomputable def charge (F : Finset I) (τ : ℝ) (y : I → ℝ) : ℝ :=
  ∑ j ∈ F.filter (fun j => τ < y j), y j

private theorem common_step (F : Finset I) (dist : I → ℝ) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ j ∈ F, 0 < dist j → t ≤ dist j := by
  induction F using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, le_rfl, by simp⟩
  | @insert j F hj ih =>
    obtain ⟨t, ht, ht1, hall⟩ := ih
    by_cases hd : 0 < dist j
    · refine ⟨min t (dist j), lt_min ht hd, (min_le_left ..).trans ht1, ?_⟩
      intro i hi hp
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact min_le_right ..
      · exact (min_le_left ..).trans (hall _ hi hp)
    · refine ⟨t, ht, ht1, ?_⟩
      intro i hi hp
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact (hd hp).elim
      · exact hall _ hi hp

private theorem hinge_perturb {y z τ t : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (ht : 0 ≤ t)
    (hstep : 0 < |y-τ| → t ≤ |y-τ|) :
    max ((1-t)*y+t*z - τ) 0 - max (y-τ) 0 ≤
      t * ((if τ ≤ y then z else 0) - (if τ < y then y else 0)) := by
  have changeLo : -t ≤ t*(z-y) := by nlinarith [mul_nonneg ht (show 0 ≤ z-y+1 by linarith)]
  have changeHi : t*(z-y) ≤ t := by nlinarith [mul_nonneg ht (show 0 ≤ 1-(z-y) by linarith)]
  rcases lt_trichotomy y τ with h | rfl | h
  · have hs := hstep (abs_pos.mpr (sub_ne_zero.mpr (ne_of_lt h)))
    rw [abs_of_neg (sub_neg.mpr h)] at hs
    rw [max_eq_right (by nlinarith : (1-t)*y+t*z-τ ≤ 0), max_eq_right (by linarith : y-τ ≤ 0),
      if_neg (not_le.mpr h), if_neg (not_lt.mpr h.le)]
    ring_nf
    exact le_rfl
  · simp only [sub_self, max_self, le_refl, if_true, lt_self_iff_false, if_false, sub_zero]
    exact max_le (by nlinarith [mul_nonneg ht hy0]) (mul_nonneg ht hz0)
  · have hs := hstep (abs_pos.mpr (sub_ne_zero.mpr (ne_of_gt h)))
    rw [abs_of_pos (sub_pos.mpr h)] at hs
    rw [max_eq_left (by nlinarith : 0 ≤ (1-t)*y+t*z-τ), max_eq_left (sub_nonneg.mpr h.le),
      if_pos h.le, if_pos h]
    exact le_of_eq (by ring)

/-- On a convex feasible set of probability vectors a minimizer charges
no more mass above the threshold than any feasible comparator gives to
the weakly above-threshold columns. -/
theorem charge_le_removed {F : Finset I} {τ : ℝ} {K : Set (I → ℝ)} {y z : I → ℝ}
    (hK : Convex ℝ K) (hy : y ∈ K) (hz : z ∈ K)
    (hybox : ∀ j ∈ F, y j ∈ Set.Icc (0 : ℝ) 1)
    (hzbox : ∀ j ∈ F, z j ∈ Set.Icc (0 : ℝ) 1)
    (optimal : ∀ x ∈ K, objective F τ y ≤ objective F τ x) :
    charge F τ y ≤ ∑ j ∈ removed F τ y, z j := by
  obtain ⟨t, ht, ht1, hstep⟩ := common_step F (fun j => |y j - τ|)
  let x := (1-t) • y + t • z
  have hx : x ∈ K := hK hy hz (sub_nonneg.mpr ht1) ht.le (by ring)
  have ho := optimal x hx
  have hu : ∑ j ∈ F, (max (x j-τ) 0 - max (y j-τ) 0) ≤
      ∑ j ∈ F, t * ((if τ ≤ y j then z j else 0) - (if τ < y j then y j else 0)) := by
    refine Finset.sum_le_sum fun j hj => ?_
    exact hinge_perturb (hybox _ hj).1 (hybox _ hj).2 (hzbox _ hj).1 (hzbox _ hj).2 ht.le
      (hstep j hj)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hu
  have hnon : 0 ≤ t * ((∑ j ∈ F, if τ ≤ y j then z j else 0) -
      (∑ j ∈ F, if τ < y j then y j else 0)) :=
    (sub_nonneg.mpr ho).trans hu
  have hd := (mul_nonneg_iff_of_pos_left ht).mp hnon
  simpa only [charge, removed, Finset.sum_filter] using (sub_nonneg.mp hd)

/-- Apply the one-stage inequality to the *same* feasible final strategy
at all rounds, and spend its unit mass only on disjoint sets of columns. -/
theorem total_charge_le_one {T : Type*} [Fintype T] [Fintype I]
    (F : T → Finset I) (K : T → Set (I → ℝ)) (y : T → I → ℝ)
    (τ : ℝ) (z : I → ℝ)
    (convex : ∀ t, Convex ℝ (K t)) (yt : ∀ t, y t ∈ K t) (zt : ∀ t, z ∈ K t)
    (box : ∀ t j, y t j ∈ Set.Icc (0 : ℝ) 1)
    (zbox : ∀ j, z j ∈ Set.Icc (0 : ℝ) 1) (norm : ∑ j, z j = 1)
    (optimal : ∀ t x, x ∈ K t → objective (F t) τ (y t) ≤ objective (F t) τ x)
    (disjoint : (↑(Finset.univ : Finset T) : Set T).PairwiseDisjoint (fun t => removed (F t) τ (y t))) :
    ∑ t, charge (F t) τ (y t) ≤ 1 := by
  classical
  calc
    _ ≤ ∑ t, ∑ j ∈ removed (F t) τ (y t), z j :=
      Finset.sum_le_sum (fun t _ => charge_le_removed (convex t) (yt t) (zt t)
        (fun j _ => box t j) (fun j _ => zbox j) (optimal t))
    _ = ∑ j ∈ Finset.univ.biUnion (fun t => removed (F t) τ (y t)), z j :=
      (Finset.sum_biUnion disjoint).symm
    _ ≤ ∑ j, z j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => (zbox j).1)
    _ = 1 := norm

#print axioms charge_le_removed
#print axioms total_charge_le_one
end Paper01.SparseMass
