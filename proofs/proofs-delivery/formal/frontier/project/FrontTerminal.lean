import FrontFiber
import Mathlib.Logic.Equiv.Prod

/-! A strategy depending only on the revealed coordinates rarely places
substantial mass on the independent, unrevealed terminal row. -/
namespace Paper01.FrontFiber
open Finset
open scoped Classical

variable {I : Type*} [Fintype I] {Z : I → Type*} [∀ i, Fintype (Z i)]

theorem terminal_mass (S : Finset I) {i : I} (hi : i ∉ S) (anchor : Z i)
    (x : (∀ i, Z i) → Z i → ℝ) (nonneg : ∀ w a, 0 ≤ x w a)
    (normalized : ∀ w, ∑ a, x w a ≤ 1)
    (visible : ∀ u w, KeyEq S u w → x u = x w) (γ : ℝ) :
    ((univ.filter (fun w => γ ≤ x w (w i))).card : ℝ) * (γ * Fintype.card (Z i)) ≤
      (Fintype.card (∀ i, Z i) : ℝ) := by
  classical
  let T := (j : {j : I // j ≠ i}) → Z j
  let e := Equiv.piSplitAt i Z
  let f (w : ∀ i, Z i) := x w (w i)
  have point (a : Z i) (t : T) : f (e.symm (a,t)) = x (e.symm (anchor,t)) a := by
    have eqx : x (e.symm (a,t)) = x (e.symm (anchor,t)) := by
      apply visible
      intro j hj
      have ne : j ≠ i := by rintro rfl; exact hi hj
      simp [e, Equiv.piSplitAt, ne]
    dsimp only [f]
    rw [eqx]
    congr 1
    simp [e, Equiv.piSplitAt]
  have average : ∑ w, f w ≤ (Fintype.card T : ℝ) := by
    rw [← e.symm.sum_comp f, Fintype.sum_prod_type, Finset.sum_comm]
    calc
      _ ≤ ∑ _t : T, (1 : ℝ) := by
        apply sum_le_sum
        intro t _
        simp only [point]
        exact normalized _
      _ = _ := by simp
  let good := univ.filter fun w => γ ≤ f w
  have markov : (good.card : ℝ)*γ ≤ ∑ w, f w := by
    calc
      _ = ∑ _w ∈ good, γ := by simp
      _ ≤ ∑ w ∈ good, f w := sum_le_sum (fun w hw => (mem_filter.mp hw).2)
      _ ≤ ∑ w, f w := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun w _ _ => nonneg w _)
  have size : Fintype.card (∀ j, Z j) = Fintype.card (Z i) * Fintype.card T :=
    (Fintype.card_congr e).trans (Fintype.card_prod _ _)
  change (good.card : ℝ) * (γ * (Fintype.card (Z i) : ℝ)) ≤ _
  rw [← mul_assoc, size, Nat.cast_mul, mul_comm (Fintype.card (Z i) : ℝ)]
  exact mul_le_mul_of_nonneg_right (markov.trans average) (Nat.cast_nonneg _)

end Paper01.FrontFiber
