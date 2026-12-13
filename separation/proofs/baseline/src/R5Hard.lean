import R5Cross
import R5Second

namespace RoundBudget
open Matched Real Finset Paper01 Paper01.FirstReadNormalForm Paper01.Adaptive
open scoped Classical
noncomputable section
variable {n R : ℕ} {s p q : ℝ}

variable {d : ℝ}
theorem hardTest [NeZero n] (hp : 0 < p) (hu : p ≤ 1) (hd : 0 < d)
    (ask : RuleB n) (t : ℕ) (f : Hist n → ℝ) (fnn : ∀ x, 0 ≤ f x) (fu : ∀ x, f x ≤ 1) :
    (∑ i, (plant p i).E (fun A => f (history ask t A))) ≤
    n * (weak n p).E (fun A => f (history ask t A)) + n/16 + 4*(p⁻¹ ^ limit p d t) +
    9 * d⁻¹ * (weak n p).E (fun A => (Reads ask t A : ℝ)) := by
  let U := fun A => addresses (history ask t A)
  let W := fun i A => factor p i (U A) A
  let Z := fun i A => if limit p d t < count i (U A) then 0 else W i A
  have h0 (i A) : 0 ≤ W i A := factor_nn hp i _ A
  have h1 (i A) : 0 ≤ Z i A := by unfold Z;split;exact le_rfl; exact h0 i A
  have h2 (i A) : Z i A ≤ W i A := by unfold Z;split;exact h0 i A;exact le_rfl
  have h3 (i A) : Z i A ≤ p⁻¹ ^ limit p d t := by
    unfold Z
    split
    · positivity
    next e => exact (factor_le hp i (U A) A).trans (pow_le_pow_right₀ ((one_le_inv₀ hp).mpr hu) (le_of_not_gt e))
  have lost (i : Fin n) : (weak n p).E (fun A => W i A - Z i A) =
      (plant p i).E (fun A => spill p d t i (history ask t A)) := by
    rw [plant_E hp hu ask t i (spill p d t i)]
    congr 1
    funext A
    by_cases h : limit p d t < count i (addresses (history ask t A)) <;> simp [Z,W,spill,U,h]
  have cross := cross_total hp hu hd ask t
  rw [Law.smul] at cross
  simp only [plant_E hp hu ask t _ f]
  rw [mul_assoc 9]
  apply test W Z (factor_unit hp hu ask t) (fun _ _ hij => (dual_E hp hu ask t hij).le) h1 h2 h3
  · simp only [lost];exact cross
  · intro A; exact fnn _
  · intro A; exact fu _

#print axioms hardTest
end
end RoundBudget

