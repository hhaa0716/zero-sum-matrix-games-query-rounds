import Mathlib.Analysis.Convex.Extreme
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! A direction annihilated by all tight rows vanishes at an extreme point
of a finite system of affine inequalities. -/
namespace Paper01.GapRationalVertex
open Set Finset Matrix

private theorem finite_step {K : Type*} (S : Finset K) (f : K → ℝ)
    (pos : ∀ i ∈ S, 0 < f i) : ∃ t : ℝ, 0 < t ∧ ∀ i ∈ S, t ≤ f i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨t, ht, h⟩ := ih (fun j hj => pos j (mem_insert_of_mem hj))
    refine ⟨min (f i) t, lt_min (pos i (mem_insert_self ..)) ht, ?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact min_le_left ..
    · exact (min_le_right ..).trans (h j hj)

theorem direction_zero {I J : Type*} [Fintype I] [Fintype J]
    (A : I → J → ℝ) (b : I → ℝ) (x : J → ℝ)
    (extreme : x ∈ ({y | ∀ i, A i ⬝ᵥ y ≤ b i} : Set (J → ℝ)).extremePoints ℝ)
    (d : J → ℝ) (ann : ∀ i, A i ⬝ᵥ x = b i → A i ⬝ᵥ d = 0) :
    d = 0 := by
  classical
  let slack (i : I) := b i - A i ⬝ᵥ x
  let deriv (i : I) := A i ⬝ᵥ d
  let safe (i : I) := if slack i = 0 then 1 else slack i / (|deriv i| + 1)
  have feas (i : I) : A i ⬝ᵥ x ≤ b i := extreme.1 i
  have slack_nonneg (i : I) : 0 ≤ slack i := sub_nonneg.mpr (feas i)
  have positive (i : I) : 0 < safe i := by
    dsimp only [safe]
    split_ifs with h
    · exact zero_lt_one
    · exact div_pos (lt_of_le_of_ne (slack_nonneg i) (Ne.symm h))
        (by linarith [abs_nonneg (deriv i)])
  obtain ⟨t, ht, hsafe⟩ := finite_step univ safe (fun i _ => positive i)
  have bound (i : I) : t * |deriv i| ≤ slack i := by
    by_cases h : slack i = 0
    · have di : deriv i = 0 := ann i ((sub_eq_zero.mp h).symm)
      simp [h, di]
    · have hd : 0 < |deriv i| + 1 := by linarith [abs_nonneg (deriv i)]
      have hs := hsafe i (mem_univ _)
      simp only [safe, if_neg h] at hs
      have hm := (le_div_iff₀ hd).mp hs
      rw [mul_add, mul_one] at hm
      linarith
  have plus (i : I) : A i ⬝ᵥ (x + t • d) ≤ b i := by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    have le := mul_le_mul_of_nonneg_left (le_abs_self (deriv i)) ht.le
    have bs := bound i
    dsimp only [slack, deriv] at bs le
    linarith
  have minus (i : I) : A i ⬝ᵥ (x - t • d) ≤ b i := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have le := mul_le_mul_of_nonneg_left (neg_le_abs (deriv i)) ht.le
    rw [mul_neg] at le
    have bs := bound i
    dsimp only [slack, deriv] at bs le
    linarith
  let := invertibleOfNonzero (two_ne_zero' ℝ)
  have eqx : x - t • d = x :=
    (mem_extremePoints_iff_left.mp extreme).2 _ minus _ plus
      (mem_openSegment_sub_add (𝕜 := ℝ) x (t • d))
  funext j
  have eqj := congrFun eqx j
  change x j - t * d j = x j at eqj
  have hz : t * d j = 0 := by linarith
  exact (mul_eq_zero.mp hz).resolve_left ht.ne'

#print axioms direction_zero
end Paper01.GapRationalVertex
