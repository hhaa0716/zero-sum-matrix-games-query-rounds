import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-! Finite Rademacher contraction, written as repeated averages over fair signs. -/

namespace Paper01.GapRadSign

variable {T : Type*} [Fintype T] [Nonempty T]

noncomputable def maximum (a : T → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty a

theorem le_maximum (a : T → ℝ) (t : T) : a t ≤ maximum a :=
  Finset.le_sup' a (Finset.mem_univ t)

theorem maximum_attained (a : T → ℝ) : ∃ t, maximum a = a t := by
  obtain ⟨t, _, ht⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty a
  exact ⟨t, ht⟩

/-- The two maximizing tests may differ. Pick the orientation of the original
coordinate that pays for their difference. -/
theorem single (a x y : T → ℝ)
    (hxy : ∀ i j, |y i - y j| ≤ |x i - x j|) :
    maximum (a + y) + maximum (a - y) ≤ maximum (a + x) + maximum (a - x) := by
  obtain ⟨p, hp⟩ := maximum_attained (a + y)
  obtain ⟨q, hq⟩ := maximum_attained (a - y)
  rw [hp, hq]
  change a p + y p + (a q - y q) ≤ _
  have hy := (le_abs_self (y p - y q)).trans (hxy p q)
  rcases le_total (x q) (x p) with hx | hx
  · rw [abs_of_nonneg (sub_nonneg.mpr hx)] at hy
    have h₁ := le_maximum (a + x) p
    have h₂ := le_maximum (a - x) q
    change a p + x p ≤ _ at h₁
    change a q - x q ≤ _ at h₂
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr hx)] at hy
    have h₁ := le_maximum (a + x) q
    have h₂ := le_maximum (a - x) p
    change a q + x q ≤ _ at h₁
    change a p - x p ≤ _ at h₂
    linarith

/-- For each score function in the list take a fresh independent fair sign,
then average the maximum over the test class. -/
noncomputable def meanMax : List (T → ℝ) → (T → ℝ) → ℝ
  | [], a => maximum a
  | z :: zs, a => (meanMax zs (a + z) + meanMax zs (a - z)) / 2

/-- Integrate the two-sign bound over an arbitrary independent list. -/
theorem one_coordinate (zs : List (T → ℝ)) (a x y : T → ℝ)
    (hxy : ∀ i j, |y i - y j| ≤ |x i - x j|) :
    meanMax zs (a + y) + meanMax zs (a - y) ≤
      meanMax zs (a + x) + meanMax zs (a - x) := by
  induction zs generalizing a with
  | nil => exact single a x y hxy
  | cons z zs ih =>
    simp only [meanMax]
    have hp := ih (a + z)
    have hm := ih (a - z)
    simp only [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] at hp hm ⊢
    linarith

/-- Coordinate-specific contractions, with an arbitrary fixed offset. -/
theorem contract {xs ys : List (T → ℝ)}
    (h : List.Forall₂ (fun y x => ∀ i j, |y i - y j| ≤ |x i - x j|) ys xs)
    (a : T → ℝ) : meanMax ys a ≤ meanMax xs a := by
  induction h generalizing a with
  | nil => exact le_rfl
  | @cons y x ys xs hxy _ ih =>
    simp only [meanMax]
    have hp := ih (a + y)
    have hm := ih (a - y)
    have hc := one_coordinate xs a x y hxy
    linarith

theorem contract_map (zs : List (T → ℝ)) (a : T → ℝ) (φ : ℝ → ℝ)
    (hφ : ∀ x y, |φ x - φ y| ≤ |x - y|) :
    meanMax (zs.map (fun z t => φ (z t))) a ≤ meanMax zs a := by
  apply contract
  induction zs with
  | nil => exact .nil
  | cons z zs ih => exact .cons (fun i j => hφ (z i) (z j)) ih

theorem hinge_lipschitz (x y : ℝ) : |max x 0 - max y 0| ≤ |x - y| := by
  rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy
  · simp [max_eq_right hx, max_eq_right hy]
  · rw [max_eq_right hx, max_eq_left hy, zero_sub, abs_neg, abs_of_nonneg hy,
      abs_of_nonpos (sub_nonpos.mpr (hx.trans hy))]
    linarith
  · rw [max_eq_left hx, max_eq_right hy, sub_zero, abs_of_nonneg hx,
      abs_of_nonneg (sub_nonneg.mpr (hy.trans hx))]
    linarith
  · rw [max_eq_left hx, max_eq_left hy]

theorem hinge (zs : List (T → ℝ)) (a : T → ℝ) :
    meanMax (zs.map (fun z t => max (z t) 0)) a ≤ meanMax zs a :=
  contract_map zs a (fun z => max z 0) hinge_lipschitz

open scoped BigOperators

/-- Explicit fair-product expectation on the sign cube. -/
noncomputable def cubeMean {d : ℕ} (f : (Fin d → Bool) → ℝ) : ℝ :=
  (1 / 2 : ℝ) ^ d * ∑ ε, f ε

private theorem sign_sum_succ {d : ℕ} (f : (Fin (d + 1) → Bool) → ℝ) :
    (∑ ε, f ε) = (∑ ε, f (Fin.cons true ε)) + (∑ ε, f (Fin.cons false ε)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (d + 1) => Bool)).sum_comp f,
      Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

theorem cubeMean_succ {d : ℕ} (f : (Fin (d + 1) → Bool) → ℝ) :
    cubeMean f = (cubeMean (fun ε => f (Fin.cons true ε)) +
      cubeMean (fun ε => f (Fin.cons false ε))) / 2 := by
  rw [cubeMean, sign_sum_succ, pow_succ]
  unfold cubeMean
  ring

/-- The signed sum over all sampled coordinates, as a score on tests. -/
noncomputable def signedTotal {d : ℕ} (z : Fin d → T → ℝ)
    (ε : Fin d → Bool) (t : T) : ℝ :=
  ∑ i, (if ε i then (1 : ℝ) else -1) * z i t

omit [Fintype T] [Nonempty T] in
private theorem signedTotal_cons {d : ℕ} (z : Fin (d + 1) → T → ℝ)
    (b : Bool) (ε : Fin d → Bool) :
    signedTotal z (Fin.cons b ε) =
      (if b then z 0 else -(z 0)) + signedTotal (fun i => z i.succ) ε := by
  funext t
  cases b <;> simp [signedTotal, Fin.sum_univ_succ, Fin.cons_succ]

/-- Identify the recurrence in the contraction lemma with a sum over all tapes.
This form also applies when the maximizer depends on the whole sign tape. -/
theorem meanMax_ofFn {d : ℕ} (z : Fin d → T → ℝ) (a : T → ℝ) :
    meanMax (List.ofFn z) a = cubeMean (fun ε => maximum (a + signedTotal z ε)) := by
  induction d generalizing a with
  | zero =>
    have hzero (ε : Fin 0 → Bool) : signedTotal z ε = 0 := by
      funext t
      simp [signedTotal]
    simp [meanMax, cubeMean, hzero]
  | succ d ih =>
    rw [List.ofFn_succ, meanMax, cubeMean_succ, ih, ih]
    simp only [signedTotal_cons, if_true, Bool.false_eq_true, if_false, sub_eq_add_neg,
      add_assoc]

end Paper01.GapRadSign
