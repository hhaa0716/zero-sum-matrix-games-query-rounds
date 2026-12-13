import J5Center
namespace Matched.Center
open Real Filter MeasureTheory
noncomputable section
universe u
variable {n : ℕ} {s Q : ℝ}
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def sharpRate (n : ℕ) (s : ℝ) :=
  min ((n:ℝ)^2) ((n:ℝ)/s^2) * (log (2+n*s^2)/log n)

/-- Coarse precisions already have a constant log ratio.  For very fine
precisions use the same estimator at a fixed larger multiple of 1/√n. -/
theorem sharpExtend [NeZero n] {B c : ℝ} (b : 1 ≤ B) (hc : 0 < c)
    (hB : B^2 ≤ (n:ℝ)) (hn : 10^17 ≤ (n:ℝ)) (hl : 1 ≤ log n)
    (big : 10^50*(log n)^8 ≤ (n:ℝ)) (hs : 0 < s) (hs1 : s < 1)
    (mid : ∀ y : ℝ, s ≤ y → 0 < y → y < 1 → B ≤ (n:ℝ)*y^2 →
      ((n:ℝ)*y^2)^2 ≤ (n:ℝ) → c*((n:ℝ)/y^2)*(log (2+n*y^2)/log n) ≤ Q)
    (alg : Estimator n μ s Q) :
    min (c/B) (1/10^69) * sharpRate n s ≤ Q := by
  have pb : 0 < B := by linarith
  have pn : 0 < (n:ℝ) := by linarith
  have pl : 0 < log n := by linarith
  have pos : 0 ≤ log (2+n*s^2) := log_nonneg (by linarith [show 0 ≤ (n:ℝ)*s^2 by positivity])
  unfold sharpRate
  by_cases hi : ((n:ℝ)*s^2)^2 ≤ (n:ℝ)
  · obtain ⟨y,py,sy,y1,hy,yhi,hmin⟩ :
        ∃ y : ℝ, 0 < y ∧ s ≤ y ∧ y < 1 ∧ B ≤ (n:ℝ)*y^2 ∧ ((n:ℝ)*y^2)^2 ≤ (n:ℝ) ∧
        min ((n:ℝ)^2) ((n:ℝ)/s^2) ≤ B * ((n:ℝ)/y^2) := by
      by_cases wide : B ≤ (n:ℝ)*s^2
      · exact ⟨s,hs,le_rfl,hs1,wide,hi,(min_le_right ..).trans
          (le_mul_of_one_le_left (by positivity) b)⟩
      let y := √(B/(n:ℝ))
      have py : 0 < y := by unfold y;positivity
      have z : y^2 = B/(n:ℝ) := Real.sq_sqrt (by positivity)
      have hy : (n:ℝ)*y^2 = B := by rw [z];field_simp
      have sy : s ≤ y := by nlinarith [le_of_mul_le_mul_left (show (n:ℝ)*s^2 ≤ n*y^2 by linarith) pn]
      have y1 : y < 1 := by nlinarith [le_of_mul_le_mul_left (show (n:ℝ)*y^2 ≤ n*(1/2:ℝ) by nlinarith [sq_nonneg (B-1)]) pn]
      refine ⟨y,py,sy,y1,hy.ge,by rwa [hy],(min_le_left ..).trans_eq ?_⟩
      rw [z];field_simp
    have lg : log (2+n*s^2) ≤ log (2+n*y^2) := log_le_log (by positivity) (by gcongr)
    refine le_trans ?_ (mid y sy py y1 hy yhi)
    rw [←mul_assoc]
    apply mul_le_mul _ (div_le_div_of_nonneg_right lg pl.le) (by positivity) (by positivity)
    refine (mul_le_mul (min_le_left _ _) hmin (by positivity) (by positivity)).trans_eq ?_
    field_simp
  · have hx : 1/2 ≤ log (2+n*s^2)/log n := by
      apply (le_div_iff₀ pl).mpr
      have z := log_le_log pn (show (n:ℝ) ≤ (2+n*s^2)^2 by
        nlinarith [show 0 ≤ (n:ℝ)*s^2 by positivity])
      rw [log_pow] at z
      norm_num at z
      linarith
    refine le_trans ?_ (uniform hn hl big hs hs1 alg)
    unfold rate
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hx 6
    let m := min ((n:ℝ)^2) ((n:ℝ)/s^2)
    have hm : 0 ≤ m := by unfold m;positivity
    have hp : 0 ≤ m * (log (2+n*s^2)/log n) := by positivity
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hp).trans
      (by linarith only [mul_le_mul_of_nonneg_right hh hp, hp])

#print axioms sharpExtend
end
end Matched.Center
