import SingleLog.DriftBridgeReview

namespace Paper01.SingleLog.BlockScale

/-- Convert the maximal estimate on the full block tape into the
dimension-dependent crossing probability and the uniform allowance. -/
theorem probability {n M H : ℕ} {E η p : ℝ} (hn : 0 < n) (hM : 0 < M)
    (hE : 0 < E) (hη : 0 ≤ η ∧ η ≤ 1/2)
    (enough : 64*M*(2*n)^3*2^M ≤ H)
    (estimate : p*(32*E*(2*(n:ℝ))^3) ≤ (1+η*((2:ℝ)^M/H))^M*(2*E)) :
    p ≤ 1/(8*(2*(n:ℝ))^3) ∧ p ≤ 1/64 := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have cube : (2:ℝ)^3 ≤ (2*(n:ℝ))^3 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) _
  have hH : 64*(M:ℝ)*(2*(n:ℝ))^3*2^M ≤ H := by exact_mod_cast enough
  have posH : (0:ℝ) < H := lt_of_lt_of_le (by positivity) hH
  have denom : 2*((M:ℝ)*2^M) ≤ 64*(M:ℝ)*(2*(n:ℝ))^3*2^M := by
    have prod := mul_le_mul_of_nonneg_right cube (show 0 ≤ (M:ℝ)*2^M by positivity)
    nlinarith only [prod, show 0 ≤ (M:ℝ)*2^M by positivity]
  have frac : (M:ℝ)*((2:ℝ)^M/H) ≤ 1/2 := by
    rw [← mul_div_assoc, div_le_iff₀ posH]
    linarith [denom.trans hH]
  have rate : (M:ℝ)*(η*((2:ℝ)^M/H)) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity)
      (by linarith [hη.2] : η ≤ 1)) (Nat.cast_nonneg M)).trans frac
  have posη := hη.1
  have scale := DriftBridgeReview.power_le_two M (by positivity) rate
  have upper := estimate.trans (mul_le_mul_of_nonneg_right scale (show 0 ≤ 2*E by positivity))
  have bound : p ≤ 1/(8*(2*(n:ℝ))^3) := by
    apply (le_div_iff₀ (by positivity)).2
    exact (mul_le_mul_iff_right₀ (show 0 < 4*E by positivity)).mp
      (show (4*E)*(p*(8*(2*(n:ℝ))^3)) ≤ (4*E)*1 by linarith only [upper])
  refine ⟨bound,bound.trans ?_⟩
  exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith only [cube])

#print axioms probability
end Paper01.SingleLog.BlockScale
