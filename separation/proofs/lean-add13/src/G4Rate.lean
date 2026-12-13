import G4Update

namespace Review.Manuscript.Observed
open Real
noncomputable section

/-- A deterministic horizon absorbs the union bound and costs at most
the stated number of actual rounds, including both players' probes. -/
theorem count_rounds {n : ℕ} {s ρ : ℝ} (hn : 3 ≤ n) (hs : 0 < s) (hu : s < 1/2)
    (hp : 0 < ρ) (hr : ρ ≤ 1/3) :
    ∃ t : ℕ, 0 < t ∧ (n:ℝ)^4 * exp (-(t:ℝ)*s^2/256) ≤ ρ ∧
      ((2*n*t:ℕ):ℝ) ≤ 3000*(n:ℝ)/s^2 * (log n + log (1/ρ)) := by
  have hn' : (3:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hpn : 0 < (n:ℝ) := by linarith
  have hl : 2/3 ≤ log n := by
    have d := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3⁻¹)
    rw [log_inv] at d
    exact le_trans (by linarith : (2:ℝ)/3 ≤ log 3) (log_le_log (by norm_num) hn')
  have hρ : 0 ≤ log (1/ρ) := log_nonneg ((one_le_div hp).mpr (by linarith))
  let x := 256*(4*log n + log (1/ρ))/s^2
  have hx : 0 < x := div_pos (by linarith) (by positivity)
  let t := ⌈x⌉₊
  refine ⟨t,Nat.ceil_pos.mpr hx,?_,?_⟩
  · have a : 256*(4*log n + log (1/ρ)) ≤ (t:ℝ)*s^2 :=
      (div_le_iff₀ (by positivity : 0 < s^2)).mp (Nat.le_ceil x)
    rw [one_div,log_inv] at a
    have b : 4*log n + (-(t:ℝ)*s^2/256) ≤ log ρ := by linarith only [a]
    have e := exp_le_exp.mpr b
    rw [exp_log hp,exp_add,show 4*log n = (↑(4:ℕ):ℝ)*log n by norm_num,
      exp_nat_mul,exp_log hpn] at e
    exact e
  · have cap : (t:ℝ) < x + 1 := Nat.ceil_lt_add_one hx.le
    have a : ((t:ℝ)-1)*s^2 < 256*(4*log n + log (1/ρ)) :=
      (lt_div_iff₀ (by positivity : 0 < s^2)).mp (show (t:ℝ)-1 < x by linarith only [cap])
    have b : 2*(t:ℝ)*s^2 ≤ 3000*(log n + log (1/ρ)) := by
      linarith only [a,hl,hρ,show s^2 ≤ 1 by nlinarith]
    push_cast
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity : 0 < s^2)).mpr
    linarith only [mul_le_mul_of_nonneg_left b hpn.le]

#print axioms count_rounds
end
end Review.Manuscript.Observed
