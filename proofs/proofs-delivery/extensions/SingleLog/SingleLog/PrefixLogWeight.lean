import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pathwise accounting for multiplicative weights. An inactive specialist
has gain zero and therefore contributes neither gain nor a weight change. -/
namespace Paper01.SingleLog.PrefixLogWeight

open Finset Set
open scoped BigOperators

/-- The logarithm of the multiplier uniformly controls its linear gain. -/
theorem scalar {x : ℝ} (hx : -(1/2 : ℝ) ≤ x) :
    x - x ^ 2 ≤ Real.log (1+x) := by
  let f := fun y : ℝ => Real.log (1+y) - y + y^2
  let slope := fun y : ℝ => y*(1+2*y)/(1+y)
  have d (y : ℝ) (hy : -(1/2 : ℝ) ≤ y) : HasDerivAt f (slope y) y := by
    have h : 1+y ≠ 0 := by linarith
    have h' := ((((hasDerivAt_id y).const_add (1:ℝ)).log h).sub (hasDerivAt_id y)).add
      (hasDerivAt_pow 2 y)
    convert h' using 1 <;> first | rfl | (simp [slope, id_eq]; field_simp; ring)
  have f0 : f 0 = 0 := by simp [f]
  suffices 0 ≤ f x by dsimp [f] at this; linarith
  by_cases h0 : 0 ≤ x
  · have mono : MonotoneOn f (Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) (fun y hy =>
        (d y (by have := mem_Ici.mp hy; linarith)).continuousAt.continuousWithinAt)
        (fun y hy => (d y (by have := mem_Ici.mp (interior_subset hy); linarith)).hasDerivWithinAt)
        (fun y hy => by have := mem_Ici.mp (interior_subset hy); dsimp [slope]; positivity)
    simpa only [f0] using mono (le_rfl : (0:ℝ) ≤ 0) h0 h0
  · have anti : AntitoneOn f (Icc (-(1/2 : ℝ)) 0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (fun y hy =>
        (d y hy.1).continuousAt.continuousWithinAt)
        (fun y hy => (d y (interior_subset hy).1).hasDerivWithinAt)
        (fun y hy => by
          obtain ⟨ha,hb⟩ := interior_subset hy
          exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg hb (by linarith)) (by linarith))
    simpa only [f0] using anti ⟨hx,le_of_not_ge h0⟩ ⟨by norm_num,le_rfl⟩ (le_of_not_ge h0)

/-- Every prefix pays at most a quadratic error per multiplication. The
initial weight may itself come from the preceding batch. -/
theorem prefix_bound {η : ℝ} (hη : 0<η ∧ η≤1/2) (w g : ℕ → ℝ) (k : ℕ)
    (hw : 0<w 0) (hg : ∀ z<k, |g z|≤1)
    (upd : ∀ z<k, w (z+1) = w z*(1+η*g z)) :
    0<w k ∧ η*(∑ z ∈ range k, g z) ≤ Real.log (w k)-Real.log (w 0)+(k:ℝ)*η^2 := by
  induction k with
  | zero => simp [hw]
  | succ k ih =>
    obtain ⟨wk,prior⟩ := ih (fun z hz => hg z (by omega)) (fun z hz => upd z (by omega))
    have ga := abs_le.mp (hg k (by omega))
    have lo : -η ≤ η*g k := by nlinarith only [mul_le_mul_of_nonneg_left ga.1 hη.1.le]
    have hi : η*g k ≤ η := by simpa only [mul_one] using mul_le_mul_of_nonneg_left ga.2 hη.1.le
    have lo' : -(1/2 : ℝ) ≤ η*g k := by linarith [hη.2]
    have pos : 0 < 1+η*g k := by linarith
    have sq : (η*g k)^2 ≤ η^2 := sq_le_sq' lo hi
    rw [upd k (by omega), Real.log_mul wk.ne' pos.ne', sum_range_succ, Nat.cast_succ]
    exact ⟨mul_pos wk pos, by linarith only [prior, scalar lo', sq]⟩

#print axioms prefix_bound
end Paper01.SingleLog.PrefixLogWeight
