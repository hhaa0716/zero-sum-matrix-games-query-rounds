import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Exponential separation between the expected MW potential and its
threshold for a large empirical saddle gap. -/
namespace Paper01.TightMWScalar

private theorem log_margin {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    s^2/128 ≤ (1+s)*Real.log (1+s/8) - 2*Real.log (1+(s/8)/2) := by
  have hb : 0 < 1+s/8 := by linarith
  have upper := Real.log_le_sub_one_of_pos (show 0 < 1+(s/8)/2 by linarith)
  have h1 : (s/8)/(1+s/8) = 1 - (1+s/8)⁻¹ := by field_simp; ring
  have h2 : s/8 - (s/8)^2 ≤ (s/8)/(1+s/8) := by
    apply (le_div_iff₀ hb).2
    nlinarith only [pow_nonneg hs.le 3]
  have low := h2.trans (h1 ▸ Real.one_sub_inv_le_log_of_pos hb)
  have hlow := mul_le_mul_of_nonneg_left low (show 0 ≤ 1+s by linarith)
  nlinarith only [hlow,upper, mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hs1), sq_nonneg s]

theorem mean_bound (n T : ℕ) (hn : 1 ≤ n) {s η : ℝ} (hs : 0 < s)
    (hs1 : s ≤ 1) (hη : η = s/8)
    (ht : 128*Real.log (6*(2*(n:ℝ))^2)/s^2 ≤ (T:ℝ)) :
    (n:ℝ)^2*(1+η/2)^(2*T) ≤ (1/12)*(1+η)^((1+s)*(T:ℝ)) := by
  subst η
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog := Real.log_le_log (show 0 < 12*(n:ℝ)^2 by positivity)
    (show 12*(n:ℝ)^2 ≤ 6*(2*(n:ℝ))^2 by nlinarith [sq_nonneg (n:ℝ)])
  have htime := (div_le_iff₀ (sq_pos_of_pos hs)).1 ht
  have margin := mul_le_mul_of_nonneg_right (log_margin hs hs1) (Nat.cast_nonneg T)
  have lexp : Real.log (12*(n:ℝ)^2) + Real.log (1+(s/8)/2)*(2*(T:ℝ)) ≤
      Real.log (1+s/8)*((1+s)*(T:ℝ)) := by
    nlinarith only [margin,hlog,htime]
  have e := Real.exp_le_exp.mpr lexp
  rw [Real.exp_add,Real.exp_log (by positivity), ← Real.rpow_def_of_pos (by positivity),
    ← Real.rpow_def_of_pos (by positivity)] at e
  rw [show (2:ℝ)*(T:ℝ) = ((2*T:ℕ):ℝ) by push_cast; ring, Real.rpow_natCast] at e
  linarith only [e]

/-- Markov in multiplicative form for the bad mass of a finite scheme. -/
theorem bad_mass (n T : ℕ) (hn : 1 ≤ n) {s η mass : ℝ} (hs : 0 < s)
    (hs1 : s ≤ 1) (hη : η = s/8)
    (ht : 128*Real.log (6*(2*(n:ℝ))^2)/s^2 ≤ (T:ℝ))
    (hm : mass*(1+η)^((1+s)*(T:ℝ)) ≤ (n:ℝ)^2*(1+η/2)^(2*T)) :
    mass ≤ 1/12 := by
  have hp : 0 < (1+η)^((1+s)*(T:ℝ)) :=
    Real.rpow_pos_of_pos (by rw [hη]; linarith) _
  exact (mul_le_mul_iff_left₀ hp).mp (hm.trans (mean_bound n T hn hs hs1 hη ht))

#print axioms mean_bound
#print axioms bad_mass
end Paper01.TightMWScalar
