import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! A uniform numerical bound for the tail after passing to the natural
quotient `n / D`. The lower cutoff on `n` is independent of `D`. -/

namespace Paper01.FareyLowerRate
open Filter

private theorem floor_log {n D : ℕ} (hn : 0 < n) (hD : 0 < D)
    (hDx : (D : ℝ) ≤ Real.log n) (hx : 2 ≤ Real.log n)
    (hxx : 16 * Real.log (Real.log n) ≤ Real.log n) :
    7 * Real.log n / 8 ≤ Real.log ((n / D : ℕ) : ℝ) := by
  have npos : 0 < (n : ℝ) := by exact_mod_cast hn
  have dpos : 0 < (D : ℝ) := by exact_mod_cast hD
  have Dn : D ≤ n := by
    exact_mod_cast (show (D : ℝ) ≤ (n : ℝ) by linarith [Real.log_le_sub_one_of_pos npos])
  have N1 : (1 : ℝ) ≤ (n / D : ℕ) := by exact_mod_cast Nat.div_pos Dn hD
  have Npos : 0 < ((n / D : ℕ) : ℝ) := by linarith
  have approx : (n : ℝ) < (D : ℝ) * ((n / D : ℕ) + 1 : ℝ) := by
    exact_mod_cast Nat.lt_mul_div_succ n hD
  have cover : (n : ℝ) ≤ (2 * (D : ℝ)) * (n / D : ℕ) := by
    nlinarith only [approx, mul_le_mul_of_nonneg_left N1 dpos.le]
  have split := Real.log_le_log npos cover
  rw [Real.log_mul (by positivity) Npos.ne', Real.log_mul (by norm_num) dpos.ne'] at split
  have c := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx
  have d := Real.log_le_log dpos hDx
  linarith only [split, c, d, hxx]

/-- For every sufficiently large `n`, simultaneously for all admissible
`D ≥ 2`, the numerical error term with the rounded-down dimension is at
most `1 / (log n)^2`. Here the depth `r` is an integer square. -/
theorem uniform :
    ∀ᶠ n : ℕ in atTop, ∀ D : ℕ, 2 ≤ D →
      (D : ℝ)^2 ≤ Real.log n / (8 * Real.log (Real.log n)) →
      let x := Real.log n
      let r : ℕ := (D - 1)^2
      let N := n / D
      (D : ℝ) * r * x^3 * Real.exp (-Real.log N / r) ≤ 1 / x^2 := by
  have lim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have small := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1/16 by norm_num)
  filter_upwards [lim.eventually_ge_atTop (2 : ℝ),
    (Real.tendsto_log_atTop.comp lim).eventually_ge_atTop (1 : ℝ),
    lim small, eventually_ge_atTop (1 : ℕ)] with n hx hy hsmall hn
  intro D hD hsize
  let x := Real.log (n : ℝ)
  let y := Real.log x
  let N := n / D
  let r := (D - 1)^2
  change 2 ≤ x at hx
  change 1 ≤ y at hy
  change ‖y‖ ≤ 1/16 * ‖x‖ at hsmall
  have xpos : 0 < x := by linarith
  have ypos : 0 < y := by linarith
  rw [Real.norm_eq_abs, abs_of_pos ypos, Real.norm_eq_abs, abs_of_pos xpos] at hsmall
  change (D : ℝ)^2 ≤ x / (8 * y) at hsize
  have d2 : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have dsq : (D : ℝ)^2 * (8*y) ≤ x :=
    (le_div_iff₀ (by positivity : 0 < 8*y)).mp hsize
  have dsqx : (D : ℝ)^2 ≤ x :=
    (le_mul_of_one_le_right (sq_nonneg (D : ℝ)) (by linarith : 1 ≤ 8*y)).trans dsq
  have dx : (D : ℝ) ≤ x := by
    nlinarith only [d2, dsqx, sq_nonneg ((D : ℝ)-1)]
  have r_eq : (r : ℝ) = ((D : ℝ) - 1)^2 := by
    simp [r, Nat.cast_sub (show 1 ≤ D by omega)]
  have rpos : 0 < (r : ℝ) := by
    rw [r_eq]
    exact sq_pos_of_pos (by linarith)
  have rD : (r : ℝ) ≤ (D : ℝ)^2 := by rw [r_eq]; linarith [d2]
  have yr : (r : ℝ) * (8*y) ≤ x :=
    (mul_le_mul_of_nonneg_right rD (by positivity)).trans dsq
  have logN : 7*x/8 ≤ Real.log N :=
    floor_log (by omega) (by omega) dx hx (by linarith only [hsmall])
  have rate : -Real.log N / r ≤ -(7*y) := by
    apply (div_le_iff₀ rpos).mpr
    linarith only [yr, logN]
  have tail : Real.exp (-Real.log N / r) ≤ 1 / x^7 := by
    calc
      _ ≤ Real.exp (-(7*y)) := Real.exp_le_exp.mpr rate
      _ = 1 / x^7 := by
        rw [Real.exp_neg, show (7:ℝ)*y = (7:ℕ)*y by norm_num,
          Real.exp_nat_mul, Real.exp_log xpos, one_div]
  change (D : ℝ) * r * x^3 * Real.exp (-Real.log N / r) ≤ 1 / x^2
  have rx : (r : ℝ) ≤ x := rD.trans dsqx
  calc
    _ ≤ x * x * x^3 * (1 / x^7) := by
      gcongr
    _ = _ := by field_simp

#print axioms uniform
end Paper01.FareyLowerRate
