import RationalGame
import RestrictedSolve
import Mathlib.Analysis.Convex.Combination

/-! A finite collection of rational feasible points which tests all linear
minima suffices for an exact rational restricted saddle. The resulting
inequality still holds for every real opponent in the original domain. -/
namespace Paper01.RationalTestGame
open Finset HiddenPath Upper

private theorem mix_dot {K J : Type} [Fintype K] [Fintype J]
    (a : K → ℚ) (b : K → J → ℚ) (c : J → ℚ) :
    (∑ j, (∑ k, a k * b k j) * c j) = ∑ k, a k * ∑ j, b k j * c j := by
  simp_rw [sum_mul, mul_sum, mul_assoc]
  exact sum_comm

theorem solve {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [Nonempty I] [Nonempty K]
    (M : I → J → ℚ) (Y : Set (J → ℝ)) (convex : Convex ℝ Y)
    (pts : K → J → ℚ) (feasible : ∀ k, (fun j => (pts k j : ℝ)) ∈ Y)
    (tests : ∀ f : J → ℝ, ∀ z ∈ Y, ∃ k, (∑ j, f j * (pts k j : ℝ)) ≤ ∑ j, f j * z j) :
    ∃ (x : I → ℚ) (y : J → ℚ) (w : ℚ),
      RestrictedSolve.Valid (fun i j => (M i j : ℝ)) Y
        ⟨fun j => (y j : ℝ), fun i => (x i : ℝ), (w : ℝ)⟩ := by
  classical
  let Q (i : I) (k : K) := ∑ j, M i j * pts k j
  obtain ⟨w,X,Z,low,up⟩ := RationalGame.rational_saddle Q
  let y (j : J) := ∑ k, Z.weight k * pts k j
  have zpos (k : K) : (0:ℝ) ≤ Z.weight k := by exact_mod_cast Z.nonneg k
  have zsum : (∑ k, (Z.weight k : ℝ)) = 1 := by exact_mod_cast Z.total
  have ymem : (fun j => (y j : ℝ)) ∈ Y := by
    have hm := convex.sum_mem (t := univ) (w := fun k => (Z.weight k : ℝ))
      (z := fun k j => (pts k j : ℝ)) (fun k _ => zpos k) zsum (fun k _ => feasible k)
    have ident : (∑ k, (Z.weight k : ℝ) • (fun j => (pts k j : ℝ))) = fun j => (y j : ℝ) := by
      funext j
      simp [y, Finset.sum_apply]
    rwa [ident] at hm
  refine ⟨X.weight,y,w,ymem,⟨fun i => ?_,?_⟩,?_,?_⟩
  · change (0:ℝ) ≤ (X.weight i : ℝ)
    exact_mod_cast X.nonneg i
  · change (∑ i, (X.weight i : ℝ)) = 1
    exact_mod_cast X.total
  · intro i
    have eq : (∑ j, y j * M i j) = payoff Z (Q i) := by
      rw [show (∑ j, y j * M i j) = _ from mix_dot Z.weight pts (M i)]
      simp only [payoff,Q,mul_comm (pts _ _) (M _ _)]
    have h := eq.trans_le (up i)
    change (∑ j, (y j : ℝ) * (M i j : ℝ)) ≤ (w : ℝ)
    exact_mod_cast h
  · intro z hz
    let f (j : J) := ∑ i, X.weight i * M i j
    obtain ⟨k,hk⟩ := tests (fun j => (f j : ℝ)) z hz
    have hq : w ≤ ∑ j, f j * pts k j := by
      rw [show (∑ j, f j * pts k j) = _ from mix_dot X.weight M (pts k)]
      exact low k
    have hr : (w : ℝ) ≤ ∑ j, (f j : ℝ) * (pts k j : ℝ) := by exact_mod_cast hq
    have h := hr.trans hk
    simpa only [DenseTransfer.dot, f, Rat.cast_sum, Rat.cast_mul, mul_comm (z _) _] using h

#print axioms solve
end Paper01.RationalTestGame
