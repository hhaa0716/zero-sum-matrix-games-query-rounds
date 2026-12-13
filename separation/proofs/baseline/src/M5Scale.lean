import V2Scale
import Edge2Boundary

namespace Review.Stair
open Filter Real Edge2.Coarse.Stair Edge2.Coarse.Stair.Boundary
noncomputable section
variable {δ e : ℝ}

def rate (δ : ℝ) := 3/δ^2+1

theorem sample (hd : 0<δ) (he : 0<e) (t : ℕ) :
    ∀ᶠ n : ℕ in atTop,
    let y := logN (t+1) n
    1 ≤ y ∧ 1 ≤ log y ∧ ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ rate δ*log y ∧
    (n:ℝ)^(0.8:ℝ) + n*exp (-(m*δ^2)) ≤ e*(n/y^2) := by
  have lim := (diverges (t+1)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have b := (logsLe t).filter_mono (le_refl _)
  filter_upwards [lim.eventually (eventually_ge_atTop (2/e)),
    lim.eventually (eventually_ge_atTop (1:ℝ)),
    (tendsto_log_atTop.comp lim).eventually (eventually_ge_atTop (1:ℝ)),
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually b,
    Matched.dominates (by norm_num : (0:ℝ)<1/15) (by norm_num : (0:ℝ)<1),
    eventually_ge_atTop (1:ℕ)] with n hy hy1 hl hb hpow hn
  let y := logN (t+1) n
  change 2/e ≤ y at hy
  change 1 ≤ y at hy1
  change 1 ≤ log y at hl
  change y ≤ log n at hb
  have yp : 0 < y := by linarith
  have lp : 0 < log y := by linarith
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have sub : y^3 ≤ (n:ℝ)^(0.2:ℝ) := by
    rw [one_mul] at hpow
    apply (pow_le_pow_left₀ yp.le (hb.trans hpow) 3).trans_eq
    rw [← Real.rpow_mul_natCast np.le]
    norm_num
  let m := ⌈3/δ^2*log y⌉₊
  have h1 : 3/δ^2*log y ≤ (m:ℝ) := Nat.le_ceil _
  have hp : 0 < (m:ℝ) := lt_of_lt_of_le (by positivity) h1
  refine ⟨hy1,hl,m,Nat.cast_pos.mp hp,?_,?_⟩
  · have hu : (m:ℝ) < 3/δ^2*log y+1 := Nat.ceil_lt_add_one (by positivity)
    change (m:ℝ) ≤ (3/δ^2+1)*log y
    linarith
  · have ha : (n:ℝ)^(0.8:ℝ) ≤ n/y^3 := by
      rw [le_div_iff₀ (by positivity)]
      apply (mul_le_mul_of_nonneg_left sub (by positivity : 0 ≤ (n:ℝ)^(0.8:ℝ))).trans_eq
      rw [← Real.rpow_add np]
      norm_num
    have hc : exp (-(m*δ^2)) ≤ 1/y^3 := by
      rw [one_div,exp_neg,inv_le_inv₀ (exp_pos _) (by positivity),← log_le_log_iff (by positivity)
        (exp_pos _),log_exp,Real.log_pow]
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at h1
      push_cast
      exact h1
    change _ ≤ e*(n/y^2)
    apply (add_le_add ha (mul_le_mul_of_nonneg_left hc np.le)).trans
    rw [div_le_iff₀ he] at hy
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hy np.le,hy]

#print axioms sample
end
end Review.Stair
