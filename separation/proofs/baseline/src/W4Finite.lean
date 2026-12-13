import W4Unified
namespace Thin
open Complexity RangeProof Filter Real BinaryReduction.WholeWindow
noncomputable section

theorem rate_minimum {n : ℕ} {s : ℝ} (hn : 2 ≤ n) (hs : 0<s) (hs' : s<1) :
    (n:ℝ)/4 ≤ RangeProof.F n s := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have lg : 1/2 ≤ log n := by
    apply le_trans _ (log_le_log (by norm_num) h)
    have l := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
    rw [log_inv] at l
    linarith
  have sq : s^2 ≤ 1 := by nlinarith
  have d : s^2/2 ≤ RangeProof.D n s := by
    apply le_min
    · nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg s)]
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have z : 0 < 1+s^2/2 := by positivity
  have low : s^2/4 ≤ log (1+RangeProof.D n s) := by
    apply le_trans _ (log_le_log z (add_le_add_right d 1))
    have l := log_le_sub_one_of_pos (inv_pos.mpr z)
    rw [log_inv] at l
    have t : (1+s^2/2)⁻¹ ≤ 1-s^2/4 := by
      rw [← one_div,div_le_iff₀ z]
      nlinarith
    linarith
  unfold RangeProof.F
  apply le_trans _ (mul_le_mul_of_nonneg_left low (show 0 ≤ (n:ℝ)/s^2 by positivity))
  exact le_of_eq (by field_simp)

/-- Finite-size version. Dimension one is excluded because D(1,s)=0 and
the joint output still needs the value of the only entry. The fallback
for small dimensions reads the whole matrix in a single batch. -/
theorem batched_finite
    (hyp : ∀ {n M : ℕ} [NeZero n] {s : ℝ} (P : Param n M s) (U : BlockParam P),
      0<s → ∀ D, Exact n D s (3*⌈(M:ℝ)/U.B⌉₊) (4*charge P)) :
    ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, ∀ [NeZero n], 2≤n → ∀ D s, 0<s → s<1 →
      ∃ R : ℕ, Exact n D s R (min ((n:ℝ)^2) (C*RangeProof.F n s)) ∧
        (R:ℝ) ≤ (10:ℝ)^10/s := by
  obtain ⟨N,up⟩ := eventually_atTop.1 (batched_pathwise hyp)
  let C := (10:ℝ)^17 + 4*N
  refine ⟨C,by unfold C;positivity,?_⟩
  intro n nz hn D s hs hs'
  have l := rate_minimum hn hs hs'
  have nn : 0 ≤ RangeProof.F n s := le_trans (by positivity) l
  have small : (n:ℝ)^2 ≤ C*RangeProof.F n s →
      ∃ R : ℕ, Exact n D s R (min ((n:ℝ)^2) (C*RangeProof.F n s)) ∧
        (R:ℝ) ≤ (10:ℝ)^10/s := by
    intro cap
    rw [min_eq_left cap]
    exact ⟨1,everything D hs,by rw [le_div_iff₀ hs,Nat.cast_one];linarith⟩
  rcases le_total n N with h|h
  · apply small
    have i : (n:ℝ) ≤ N := by exact_mod_cast h
    have m : 4*(n:ℝ) ≤ C := by unfold C;linarith
    apply le_trans _ (mul_le_mul_of_nonneg_right m nn)
    linarith only [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg n)]
  rcases le_total ((n:ℝ)^2) (C*RangeProof.F n s) with k|k
  · exact small k
  rw [min_eq_right k]
  obtain ⟨R,y,r⟩ := up n h D s hs hs'
  have g : (10:ℝ)^17 ≤ C := by unfold C;linarith [Nat.cast_nonneg (α:=ℝ) N]
  exact ⟨R,y.more (mul_le_mul_of_nonneg_right g nn),r⟩
#print axioms rate_minimum
#print axioms batched_finite
end
end Thin
