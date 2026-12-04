import DenseCounts

/-! Half-page bound for the two non-group samples in the basic dense
schedule. All sample counts below are the actual rounded counts. -/

namespace Paper01.Upper.DenseCounts
open Filter Paper01.DrawCounts

private theorem standard_sample_bound {δ ξ : ℝ} (hd : 0 < δ) {n : ℕ}
    (hn : 4 ≤ n) (hl : 1 ≤ Real.log (n:ℝ)) (hf : -Real.log ξ ≤ Real.log (n:ℝ)) :
    let D := (2:ℝ)^clippingExponent n (1/4)
    let target := Real.sqrt n * Real.log (2*(n:ℝ))
    (columnDraws n (netSize n δ) D δ ξ : ℝ) ≤ 16*cCoeff δ⁻¹*target ∧
    (empiricalDraws n δ ξ : ℝ) ≤ 2*eCoeff δ⁻¹*target := by
  dsimp only
  have hn1 : 1 ≤ n := by omega
  have hnr : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (n:ℝ) := by linarith
  have lu : 0 ≤ Real.log (n:ℝ) := by linarith
  have log2up : Real.log (n:ℝ) ≤ Real.log (2*(n:ℝ)) :=
    Real.log_le_log hnpos (by linarith)
  have l4 : Real.log (4*(n:ℝ)) ≤ 2*Real.log (n:ℝ) := by
    rw [Real.log_mul (by norm_num) hnpos.ne']
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<4) hnr]
  have l2 : Real.log (2*(n:ℝ)) ≤ Real.log (4*(n:ℝ)) :=
    Real.log_le_log (by positivity) (by linarith)
  have l3 : Real.log (2*(n:ℝ)+1) ≤ Real.log (4*(n:ℝ)) :=
    Real.log_le_log (by positivity) (by linarith)
  let U := (n:ℝ)^(1/4:ℝ)
  have hu : 1 ≤ U := Real.one_le_rpow (by linarith) (by norm_num)
  have hu0 : 0 ≤ U := by linarith
  have hg := clipping_factor_growth hn1 (show (0:ℝ) ≤ 1/4 by norm_num) (by norm_num)
  have hc := step_counts (n := n) (T := 1) (δ := δ) (ξ := ξ) (η := 1) (V := 1)
    (P := δ⁻¹) (X := 1) (U := U) (D := (2:ℝ)^clippingExponent n (1/4))
    (L := 2*Real.log (n:ℝ)) (by norm_num) hu (by linarith) (by positivity)
    (by norm_num) hd (by simp) (by positivity) hg (by norm_num) (by simpa using hu)
    (by norm_num) l4 (l2.trans l4) (l3.trans l4) (by linarith) hn1 (by linarith)
  dsimp only at hc
  simp only [one_pow, mul_one, one_mul] at hc
  have hlogpow : Real.log (n:ℝ) ≤ 4*U := by
    have hp := Real.log_le_rpow_div hnpos.le (by norm_num : (0:ℝ)<1/4)
    dsimp [U]
    linarith
  have hmul : U*U = Real.sqrt n := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hnpos]
    norm_num
  have power : (Real.log (n:ℝ))^2 ≤ (4*U)*Real.log (2*(n:ℝ)) := by
    rw [pow_two]
    exact mul_le_mul hlogpow log2up lu (by positivity)
  have line : U*(2*Real.log (n:ℝ))^2 ≤ 16*(Real.sqrt n * Real.log (2*(n:ℝ))) := by
    rw [← hmul]
    nlinarith [mul_le_mul_of_nonneg_left power hu0]
  have cs : 0 ≤ cCoeff δ⁻¹ := by unfold cCoeff kCoeff; positivity
  have es : 0 ≤ eCoeff δ⁻¹ := by unfold eCoeff; positivity
  have hsqrt : 1 ≤ Real.sqrt n := by rw [← hmul]; exact one_le_mul_of_one_le_of_one_le hu hu
  have ln : Real.log (n:ℝ) ≤ Real.sqrt n * Real.log (2*(n:ℝ)) :=
    log2up.trans (le_mul_of_one_le_left (lu.trans log2up) hsqrt)
  constructor
  · exact hc.1.trans (by linarith only [mul_le_mul_of_nonneg_left line cs])
  · exact hc.2.2.trans (by linarith only [mul_le_mul_of_nonneg_left ln es])

/-- At fixed precision and per-call failure budget, the column net draw and
each empirical draw both fit the O(√n log(2n)) allocation for lines. -/
theorem basic_sample_counts {δ ξ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      let D := (2:ℝ)^clippingExponent n (1/4)
      let target := Real.sqrt n * Real.log (2*(n:ℝ))
      (columnDraws n (netSize n δ) D δ ξ : ℝ) ≤ C*target ∧
      (empiricalDraws n δ ξ : ℝ) ≤ C*target := by
  have cs : 0 < cCoeff δ⁻¹ := by unfold cCoeff kCoeff; positivity
  have es : 0 < eCoeff δ⁻¹ := by unfold eCoeff; positivity
  refine ⟨16*cCoeff δ⁻¹ + 2*eCoeff δ⁻¹, by linarith, ?_⟩
  have diverges := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (4:ℕ), diverges.eventually_ge_atTop 1,
    diverges.eventually_ge_atTop (-Real.log ξ)] with n hn hl hf
  obtain ⟨hcol, hemp⟩ := standard_sample_bound hd hn hl hf
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have htarget : 0 ≤ Real.sqrt n * Real.log (2*(n:ℝ)) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (by linarith))
  exact ⟨hcol.trans (mul_le_mul_of_nonneg_right (by linarith) htarget),
         hemp.trans (mul_le_mul_of_nonneg_right (by linarith) htarget)⟩

#print axioms basic_sample_counts
end Paper01.Upper.DenseCounts
