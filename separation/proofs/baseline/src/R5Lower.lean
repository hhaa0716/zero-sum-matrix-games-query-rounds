import R5Growth
import R5Rounds

namespace RoundBudget
open Matched Real Finset Paper01 Paper01.FirstReadNormalForm Paper01.Adaptive
open scoped Classical
noncomputable section
variable {n R : ℕ} {s p q : ℝ}

open MeasureTheory Filter
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {D : BinaryReduction.WholeWindow.InputClass}

/-- The lower comparison factor is independent even of s.
Only the threshold for n and the minimum linear multiplier depend on accuracy. -/
theorem lower_thirteen [NeZero n] (hp : 0 < p) (hu : p ≤ 1/2) (gap : s+2*p<1)
    (hn : 8192 ≤ (n:ℝ)*p^4) (h100 : 100 < (n:ℝ)) (hq : 1 ≤ q) (oq : p⁻¹ ≤ 1000*q)
    (alg : FirstReadAlgorithm (n:=n) μ D .value s R (n*q)) :
    depth n q ≤ 22*R := by
  have k := rounds_cost hp hu gap hq hn alg
  have r : R≠0 := by
    rintro rfl
    simp only [limit,pow_zero,mul_one] at k
    exact h100.not_ge k
  have e := end_growth hp (by linarith : 100 ≤ 1000*q) oq R k
  have c : star 1000 ≤ 7 := by
    rw [star_le]
    have l := tower_bound 6
    have e : 1000 ≤ exp (tower 6) := by
      have b : (2.7:ℝ)^7 ≤ exp 7 := by
        rw [show (7:ℝ) = (7:ℕ)*1 by norm_num,exp_nat_mul]
        exact pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
      exact le_trans (by norm_num : (1000:ℝ) ≤ (2.7:ℝ)^7)
        (b.trans (exp_le_exp.mpr (by norm_num at l; exact l)))
    exact e
  have t := star_product (by norm_num : (1:ℝ)≤1000) hq
  unfold depth
  omega

theorem theorem13_lower (hs : 0 < s) (hs' : s<1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n]
      (D : BinaryReduction.WholeWindow.InputClass) (q : ℝ), C ≤ q → q ≤ n →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (R : ℕ),
      FirstReadAlgorithm (n:=n) μ D .value s R (n*q) → depth n q ≤ 22*R := by
  let p := (1-s)/4
  have hp : 0<p := by unfold p;linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (8192 / p^4)
  refine ⟨max 1 p⁻¹,le_max_left ..,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop (100:ℕ)] with n hNn hn
  intro _ D q hq _ Ω _ μ _ R alg
  have h : 8192 / p^4 < n := hN.trans_le (by exact_mod_cast hNn)
  obtain ⟨q1,q2⟩ := max_le_iff.mp hq
  exact lower_thirteen hp (by unfold p;linarith) (by unfold p;linarith)
    ((div_lt_iff₀ (by positivity)).mp h).le (by exact_mod_cast hn) q1 (by linarith) alg

#print axioms lower_thirteen
#print axioms theorem13_lower
end
end RoundBudget

