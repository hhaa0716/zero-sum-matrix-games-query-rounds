import W4Data
import Z3Facts

namespace Thin
open Batch2 Real BinaryReduction.FrontTwoBatch Finset
open scoped Classical
noncomputable section

/-- All possible row-column crossings of the candidate list are charged
only once, proportionally to the length of the (possibly short) block. -/
theorem rectangle_charge {n M m : ℕ} {s : ℝ} {P : Param n M s}
    (U : BlockParam P) (hm : m≤M) (R : Finset (Cell n)) (hc : R.card≤m*(U.K+1)) :
    (((R.image Prod.fst ×ˢ R.image Prod.snd).card):ℝ) ≤ 3*((m:ℝ)/M)*charge P := by
  have pos := P.mp
  have h : 0 ≤ (m:ℝ)/M := by positivity
  have u : (m:ℝ)/M ≤ 1 := (div_le_one pos).mpr (by exact_mod_cast hm)
  have e : (n:ℝ) ≤ 3*charge P := by
    have r := mul_le_mul_of_nonneg_left P.pm P.np.le
    unfold charge
    linarith [P.np]
  rw [Finset.card_product,Nat.cast_mul]
  calc
    _ ≤ ((m:ℝ)*(U.K+1))^2 := by
      rw [pow_two]
      exact mul_le_mul (by exact_mod_cast Finset.card_image_le.trans hc)
        (by exact_mod_cast Finset.card_image_le.trans hc) (by positivity) (by positivity)
    _ = ((m:ℝ)/M)^2 * ((M:ℝ)*(U.K+1))^2 := by field_simp
    _ ≤ ((m:ℝ)/M) * n :=
      mul_le_mul (sq_le h u) U.size (sq_nonneg _) h
    _ ≤ ((m:ℝ)/M)*(3*charge P) := mul_le_mul_of_nonneg_left e h
    _ = _ := by ring

#print axioms rectangle_charge
end
end Thin
