import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! Uniform numerical cutoff for the determinant argument of Appendix J.6.
The dimension threshold depends only on the exponent and the chosen block
multiple. The rank and the denominator can both grow with dimension. -/

namespace RankCheck.GridRegime

open Filter
open scoped Topology

private theorem one_block {c x : ℝ} (K h r : ℕ) (hK : 2 ≤ K) (hx : 0 < x)
    (hgrid : (h : ℝ)^2 * (r : ℝ) ≤ x^(2-c)) :
    ((h : ℝ) * (4 * Real.sqrt (↑(K*r) : ℝ)))^K * (1/(20*x))^(K-1) ≤
    (4 * Real.sqrt (K : ℝ))^K * x ^ (1 - (K : ℝ)*c/2) := by
  have hs : (h : ℝ) * Real.sqrt (r : ℝ) ≤ x ^ ((2-c)/2) := by
    have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
    have tmp := Real.sqrt_le_sqrt hgrid
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hh, Real.sqrt_eq_rpow (x ^ _),
      ← Real.rpow_mul hx.le] at tmp
    convert tmp using 2
    ring
  have hroot :
      (h : ℝ) * (4 * Real.sqrt (↑(K*r) : ℝ)) ≤
      (4 * Real.sqrt (K : ℝ)) * x ^ ((2-c)/2) := by
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg K)]
    calc
      _ = (4 * Real.sqrt (K : ℝ)) * ((h : ℝ) * Real.sqrt (r : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
  have hrec : 1/(20*x) ≤ 1/x := one_div_le_one_div_of_le hx (by linarith)
  have hde : ((K-1 : ℕ) : ℝ) = (K : ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
  calc
    _ ≤ ((4 * Real.sqrt (K : ℝ)) * x ^ ((2-c)/2))^K * (1/x)^(K-1) := by gcongr
    _ = (4 * Real.sqrt (K : ℝ))^K * ((x ^ ((2-c)/2))^K / x^(K-1)) := by
      rw [mul_pow, div_pow, one_pow]
      ring
    _ = _ := by
      congr 1
      rw [← Real.rpow_natCast (x ^ _) K, ← Real.rpow_mul hx.le,
        ← Real.rpow_sub_natCast hx.ne', hde]
      congr 1
      ring

/-- At the strict precision, the scaled upper bound for any nonsingular
`Kr` minor falls below the integer gap, uniformly in the rank and grid
denominator subject to `h²r ≤ x^(2-c)`. -/
theorem eventually_grid_budget (c : ℝ) (K : ℕ) (hK : 2 ≤ K)
    (hc : 2 < (K : ℝ)*c) :
    ∀ᶠ x : ℝ in atTop, ∀ h r : ℕ, 1 ≤ h → 1 ≤ r →
      (h : ℝ)^2 * (r : ℝ) ≤ x^(2-c) →
      (h : ℝ)^(K*r) * ((4 * Real.sqrt (↑(K*r) : ℝ))^(K*r) *
        (1/(20*x))^(K*r-r)) < 1 := by
  let a := (K : ℝ)*c/2 - 1
  have ha : 0 < a := by dsimp [a]; linarith
  have ht : Tendsto (fun x : ℝ => (4 * Real.sqrt (K : ℝ))^K * x^(-a)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop ha).const_mul ((4 * Real.sqrt (K : ℝ))^K)
  filter_upwards [eventually_gt_atTop (0:ℝ), ht.eventually_lt tendsto_const_nhds zero_lt_one]
    with x hx ht'
  intro h r _ hr hgrid
  have ha' : 1 - (K : ℝ)*c/2 = -a := by dsimp [a]; ring
  have hsmall := one_block K h r hK hx hgrid
  rw [ha'] at hsmall
  have hpow := pow_lt_one₀ (by positivity)
    (lt_of_le_of_lt hsmall ht') (by omega : r ≠ 0)
  have heq : K*r-r = (K-1)*r := by rw [Nat.sub_mul, one_mul]
  simpa only [heq, pow_mul, mul_pow, mul_assoc] using hpow

/-- A fixed grid denominator, or a fixed factor in a rank bound, is
absorbed into half of the exponent slack. -/
theorem eventually_absorb_constant (b c : ℝ) (hb : 0 ≤ b) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, ∀ t : ℝ, t ≤ x^(2-c) → b*t ≤ x^(2-c/2) := by
  have hconst : ∀ᶠ x : ℝ in atTop, b ≤ x^(c/2) :=
    (tendsto_rpow_atTop (half_pos hc)).eventually_ge_atTop b
  filter_upwards [hconst, eventually_gt_atTop (0 : ℝ)] with x hbig hx
  intro t ht
  calc
    b*t ≤ b*x^(2-c) := mul_le_mul_of_nonneg_left ht hb
    _ ≤ x^(c/2)*x^(2-c) := mul_le_mul_of_nonneg_right hbig (Real.rpow_nonneg hx.le _)
    _ = x^(2-c/2) := by rw [← Real.rpow_add hx]; congr 1; ring

/-- Explicit crossover in the other precision regime. This is the
dimension-free arithmetic factor multiplying the sampling bound in J.6. -/
theorem coarse_precision_log_bound (h r : ℕ) {s : ℝ} (hs : 0 < s)
    (hscale : 1 ≤ (h : ℝ)^4 * (r : ℝ)^2 * s^3) :
    (1/s) * Real.log (2/s) ≤ 4*(h : ℝ)^2*r := by
  have ht : (0 : ℝ) < 2/s := by positivity
  have hsqrt : Real.sqrt (2/s) ≤ 2*(h : ℝ)^2*r*s := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, (div_le_iff₀ hs).mpr ?_⟩
    nlinarith
  have hlog := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 ht)
  rw [Real.log_sqrt ht.le] at hlog
  calc
    (1/s) * Real.log (2/s) = Real.log (2/s)/s := by ring
    _ ≤ _ := (div_le_iff₀ hs).mpr (by linarith)

end RankCheck.GridRegime
