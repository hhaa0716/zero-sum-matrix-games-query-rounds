import GapRadMax
import GapRadShell

namespace Paper01.GapRadClass

open Finset
open scoped BigOperators

variable {I J H K : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [Fintype H] [DecidableEq H] [Nonempty K]

/-- A blockwise bound for the absolute Rademacher supremum of a linear class.
An empty block contributes zero (Lean has `Real.log 0 = 0`). Energy bounds
are on the fixed coefficient columns; test vectors may form an infinite class. -/
theorem expected_abs_sup (block : J → H) (z : K → J → ℝ) (a : I → J → ℝ)
    (b V : H → ℝ) (hb : ∀ h, 0 ≤ b h) (hV : ∀ h, 0 ≤ V h)
    (hz : ∀ k h, (∑ j : J with block j = h, |z k j|) ≤ b h)
    (ha : ∀ j, (∑ i, (a i j) ^ 2) ≤ V (block j)) :
    (∑ ε : I → Bool, GapRadMax.signMass I *
      (⨆ k, |∑ j, z k j * (∑ i, GapRadMax.sign (ε i) * a i j)|)) ≤
      ∑ h, b h * Real.sqrt (2 * V h * Real.log (2 * (Fintype.card {j // block j = h} : ℝ))) := by
  classical
  let B (h : H) := Real.sqrt (2 * V h * Real.log (2 * (Fintype.card {j // block j = h} : ℝ)))
  refine GapRadShell.sup_abs_mean_le_of_selectors block (fun _ : I → Bool ↦ GapRadMax.signMass I) z
    (fun (ε : I → Bool) (j : J) ↦ ∑ i, GapRadMax.sign (ε i) * a i j) b B
    (fun _ ↦ GapRadMax.signMass_nonneg I) hz hb (fun _ ↦ Real.sqrt_nonneg _) ?_
  intro h inst q
  let A (j : {j // block j = h}) (i : I) := a i j
  have henergy (j : {j // block j = h}) : (∑ i, (A j i) ^ 2) ≤ V h := by
    simpa only [A, j.property] using ha j
  refine le_trans ?_ (GapRadMax.rademacher_abs_max A (hV h) henergy)
  refine sum_le_sum fun ε _ ↦ mul_le_mul_of_nonneg_left ?_ (GapRadMax.signMass_nonneg I)
  exact le_sup' (fun j ↦ |GapRadMax.form (A j) ε|) (mem_univ (q ε))

/-- For coefficients in the unit interval in absolute value, the number of
sampled coordinates is an admissible common energy bound. -/
theorem expected_abs_sup_unit (block : J → H) (z : K → J → ℝ) (a : I → J → ℝ)
    (b : H → ℝ) (hb : ∀ h, 0 ≤ b h)
    (hz : ∀ k h, (∑ j : J with block j = h, |z k j|) ≤ b h)
    (ha : ∀ i j, |a i j| ≤ 1) :
    (∑ ε : I → Bool, GapRadMax.signMass I *
      (⨆ k, |∑ j, z k j * (∑ i, GapRadMax.sign (ε i) * a i j)|)) ≤
      ∑ h, b h * Real.sqrt (2 * (Fintype.card I : ℝ) *
        Real.log (2 * (Fintype.card {j // block j = h} : ℝ))) := by
  apply expected_abs_sup block z a b (fun _ ↦ (Fintype.card I : ℝ)) hb (fun _ ↦ Nat.cast_nonneg _) hz
  intro j
  calc
    (∑ i, (a i j) ^ 2) ≤ ∑ _ : I, (1 : ℝ) := by
      apply sum_le_sum
      intro i _
      obtain ⟨hl, hu⟩ := abs_le.mp (ha i j)
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 1 + a i j by linarith)]
    _ = _ := by simp

#print axioms expected_abs_sup_unit

end Paper01.GapRadClass
