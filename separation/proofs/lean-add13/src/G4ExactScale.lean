import G4ExactModel

/-! Transfer the exact-feedback bound to the logarithmic factor in the
noisy model, uniformly on every fixed polynomial window below 1/2. -/
namespace Review.Manuscript.Observed
open Real Filter
noncomputable section

theorem scale_log {α : ℝ} (ha : 0 ≤ α) (hu : α < 1/2) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, (n:ℝ)^(-α)/2 ≤ s →
    ((1-2*α)/2) * min (log n) (log (1+log n/s^2)) ≤ log (1+min (n*s^2) (log n/s^2)) := by
  have hc : 0 < 1 - 2*α := by linarith
  have logs : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1:ℕ),logs.eventually (eventually_ge_atTop
    (4*log 2/(1-2*α)))] with n hn big
  intro s hs
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have pn : 0 < (n:ℝ) := by linarith
  have pref : 0 ≤ (1-2*α)/2 := by positivity
  rcases le_total ((n:ℝ)*s^2) (log n/s^2) with h|h
  · rw [min_eq_left h]
    apply le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) pref)
    have lo : (n:ℝ)*((n:ℝ)^(-α)/2)^2 ≤ 1+n*s^2 := by
      exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs 2) pn.le)
        (le_add_of_nonneg_left zero_le_one)
    refine le_trans ?_ (log_le_log (by positivity) lo)
    rw [log_mul pn.ne' (by positivity),log_pow,
        log_div (by positivity) (by norm_num),log_rpow pn]
    norm_num
    linarith only [(div_le_iff₀ hc).mp big]
  · rw [min_eq_right h]
    apply le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) pref)
    have lp := log_nonneg hp
    exact mul_le_of_le_one_left (log_nonneg (le_add_of_nonneg_right (by positivity))) (by linarith)

#print axioms scale_log
end
end Review.Manuscript.Observed
