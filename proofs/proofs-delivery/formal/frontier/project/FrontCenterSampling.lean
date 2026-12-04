import FrontMass
import FrontTwoRate
import IntervalSolver

namespace Paper01.FrontCenterSampling
open Upper Upper.IntervalSolver Finset
noncomputable section

def smoothMix {n : ℕ} [NeZero n] (x : Mix (Fin n)) : Mix (Fin n) :=
  ⟨fun j => (x.val j+1/(n:ℝ))/2, by
    constructor
    · intro j
      exact div_nonneg (add_nonneg (x.property.1 j) (by positivity)) (by norm_num)
    · rw [←Finset.sum_div, Finset.sum_add_distrib, x.property.2]
      have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
      simp [hn]⟩

def cap {n : ℕ} [NeZero n] (b : ℝ) (x : Mix (Fin n)) : Fin n → ℝ :=
  fun j => (2:ℝ)^(clippingExponent n b)*(smoothMix x).val j

theorem cap_order {n : ℕ} [NeZero n] {a b : ℝ} (hab : a≤b)
    (x : Mix (Fin n)) (j : Fin n) : 0 ≤ cap a x j ∧ cap a x j ≤ cap b x j := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (NeZero.pos n)
  have hlog : 0 ≤ Real.logb 2 (2*(n:ℝ)) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have ord : clippingExponent n a ≤ clippingExponent n b :=
    Nat.add_le_add_left (Nat.ceil_mono (mul_le_mul_of_nonneg_right hab hlog)) _
  constructor
  · exact mul_nonneg (by positivity) ((smoothMix x).property.1 j)
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ord)
      ((smoothMix x).property.1 j)

theorem tail_eq {n : ℕ} [NeZero n] (b : ℝ) (x : Mix (Fin n)) (q : Fin n → ℝ) :
    FrontCover.tailMass q (cap b x) = DensePotential.clipped (clippingExponent n b)
      (1/(n:ℝ)) x.val q := rfl

end
end Paper01.FrontCenterSampling
