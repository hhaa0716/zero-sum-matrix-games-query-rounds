import DensePotential
import DyadicParameters

/-! The dense-trial mass charge with the exact ceilings and the constant
selected in §3 of the manuscript. -/

open scoped BigOperators
open Finset Paper01.Upper
namespace Paper01.DensePotential

theorem clipping_total_for_precision {n T : ℕ} (hn : 1 ≤ n) (a : ℝ) (ha : 0 < a)
    (p : ℕ → Fin n → ℝ) (hp : ∀ t j, 0 ≤ p t j) (hprob : ∀ t, ∑ j, p t j = 1)
    (hmin : ∀ i < T, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → potential (potentialDepth n) (p i) ≤
      potential (potentialDepth n) (fun j => p i j + t*(p (i+1) j - p i j))) :
    ∑ i ∈ range T, clipped (clippingExponent n a) (1/(n:ℝ)) (p i) (p (i+1)) ≤ 8/a := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hm8 := clippingExponent_min n a
  have hgrid : (2:ℝ)⁻¹ ^ potentialDepth n ≤ 1 / (n:ℝ) := by
    simpa only [one_div, inv_pow] using (potentialDepth_covers hn)
  have htotal := clipping_total (T := T) (m := clippingExponent n a)
    (1/(n:ℝ)) p hp hprob (by positivity) hgrid (by omega) hmin
  have hm : 4 ≤ clippingExponent n a := by omega
  rw [Nat.cast_sub hm, Nat.cast_ofNat] at htotal
  have hm' : (4:ℝ) < (clippingExponent n a : ℝ) :=
    by exact_mod_cast (by omega : 4 < clippingExponent n a)
  apply le_trans _ (potential_charge_constant hn ha)
  exact (le_div_iff₀ (by linarith)).mpr (by simpa only [mul_comm] using htotal)

#print axioms clipping_total_for_precision

end Paper01.DensePotential
