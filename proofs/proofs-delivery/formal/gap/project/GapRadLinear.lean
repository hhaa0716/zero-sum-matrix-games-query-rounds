import GapRadSign
import GapRadClass

/-! From finite hinge contraction to blockwise estimates of linear forms.
The independent signs are shared by the features and the intercept. -/

namespace Paper01.GapRadLinear

open scoped BigOperators
open GapRadSign GapRadMax

variable {J T : Type*} [Fintype J] [Fintype T] [Nonempty T] {d : ℕ}

noncomputable def affine (z : T → J → ℝ) (u : T → ℝ) (a : Fin d → J → ℝ)
    (i : Fin d) (t : T) : ℝ := (∑ j, z t j * a i j) - u t

noncomputable def paired (z : T → J → ℝ) (a : Fin d → J → ℝ)
    (ε : Fin d → Bool) (t : T) : ℝ :=
  ∑ j, z t j * ∑ i, sign (ε i) * a i j

omit [Fintype T] [Nonempty T] in
private theorem signed_affine (z : T → J → ℝ) (u : T → ℝ) (a : Fin d → J → ℝ)
    (ε : Fin d → Bool) (t : T) :
    signedTotal (affine z u a) ε t = paired z a ε t - u t * ∑ i, sign (ε i) := by
  change (∑ i, sign (ε i) * ((∑ j, z t j * a i j) - u t)) = _
  simp only [paired, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  · exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem intercept_bound (d : ℕ) :
    (∑ ε : Fin d → Bool, signMass (Fin d) * |∑ i, sign (ε i)|) ≤
      Real.sqrt (2 * (d : ℝ) * Real.log 2) := by
  have h := rademacher_abs_max (J := Unit) (ι := Fin d) (fun _ _ => 1)
    (V := (d : ℝ)) (Nat.cast_nonneg d) (by simp)
  simpa [form, Finset.univ_unique] using h

/-- The free intercept has unit absolute size and costs one scalar
Rademacher sum. The bound on the linear part can come from any block
decomposition. Scores are summed over the observations. -/
theorem hinge_of_paired (z : T → J → ℝ) (u : T → ℝ) (a : Fin d → J → ℝ)
    (hu : ∀ t, |u t| ≤ 1) {B : ℝ}
    (hB : (∑ ε : Fin d → Bool, signMass (Fin d) * (⨆ t, |paired z a ε t|)) ≤ B) :
    meanMax (List.ofFn (fun i t => max (affine z u a i t) 0)) 0 ≤
      B + Real.sqrt (2 * (d : ℝ) * Real.log 2) := by
  classical
  have hhinge := hinge (List.ofFn (affine z u a)) 0
  rw [List.map_ofFn] at hhinge
  refine hhinge.trans ?_
  rw [meanMax_ofFn, cubeMean, Finset.mul_sum]
  simp only [zero_add]
  have hb (ε : Fin d → Bool) : maximum (signedTotal (affine z u a) ε) ≤
      (⨆ t, |paired z a ε t|) + |∑ i, sign (ε i)| := by
    obtain ⟨t, ht⟩ := maximum_attained (signedTotal (affine z u a) ε)
    rw [ht, signed_affine]
    have hp : |paired z a ε t| ≤ ⨆ k, |paired z a ε k| :=
      le_ciSup (Finite.bddAbove_range (fun k => |paired z a ε k|)) t
    have hi : |u t * ∑ i, sign (ε i)| ≤ |∑ i, sign (ε i)| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hu t)
    linarith only [hp, hi, le_abs_self (paired z a ε t), neg_abs_le (u t * ∑ i, sign (ε i))]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun ε _ =>
    mul_le_mul_of_nonneg_left (hb ε) (signMass_nonneg (Fin d)))
  simp only [mul_add, Finset.sum_add_distrib] at hs
  have hmass : signMass (Fin d) = (1 / 2 : ℝ) ^ d := by simp [signMass]
  simpa only [←hmass] using hs.trans (add_le_add hB (intercept_bound d))

/-- An unconditional per-sample Rademacher bound for the hinge class with
a free bounded intercept. No dependence on the number of candidate tests
appears in the right-hand side. -/
theorem hinge_shell {H : Type*} [Fintype H] [DecidableEq H]
    (block : J → H) (z : T → J → ℝ) (u : T → ℝ) (a : Fin d → J → ℝ) (b : H → ℝ)
    (hb : ∀ h, 0 ≤ b h)
    (hz : ∀ t h, (∑ j : J with block j = h, |z t j|) ≤ b h)
    (hu : ∀ t, |u t| ≤ 1) (ha : ∀ i j, |a i j| ≤ 1) :
    meanMax (List.ofFn (fun i t => max (affine z u a i t) 0)) 0 ≤
      (∑ h, b h * Real.sqrt (2 * (d : ℝ) *
        Real.log (2 * (Fintype.card {j // block j = h} : ℝ)))) +
        Real.sqrt (2 * (d : ℝ) * Real.log 2) := by
  apply hinge_of_paired z u a hu
  simpa only [paired, Fintype.card_fin] using
    GapRadClass.expected_abs_sup_unit block z a b hb hz ha

#print axioms hinge_shell

end Paper01.GapRadLinear
