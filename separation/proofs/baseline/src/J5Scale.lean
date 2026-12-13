import V9Span
import V9Weak

namespace Matched.Center
open Real Filter
noncomputable section
variable {n : ℕ} {x D θ B u s : ℝ}

theorem largeN : ∀ᶠ n : ℕ in atTop, 10^17 ≤ (n:ℝ) ∧ 1 ≤ log n ∧
    10^50*(log n)^8 ≤ (n:ℝ) := by
  have lt : Tendsto (fun n : ℕ => log n) atTop atTop := Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop
  filter_upwards [dominates (by norm_num : (0:ℝ)<1/8) (by norm_num : (0:ℝ)<10^7),
    lt.eventually (eventually_ge_atTop 1),eventually_ge_atTop (10^17)] with n a b c
  refine ⟨by exact_mod_cast c,b,?_⟩
  have l : 0 < log n := by linarith
  have h := pow_le_pow_left₀ (by positivity) a 8
  rw [← rpow_mul_natCast (Nat.cast_nonneg n),show (1:ℝ)/8*↑(8:ℕ) = 1 by norm_num,rpow_one] at h
  linarith [show 0 ≤ (log n)^8 by positivity]

theorem markOK (hx : 10^16 ≤ x) (hD : D = log (2+x)) (eq : θ = 1000000*D/x) :
    1 ≤ D ∧ 0 < θ ∧ θ ≤ 1/4 ∧ θ ≤ 1/exp (D/4) := by
  have px : 0 < x := by linarith
  have big : 1 ≤ D := by
    rw [hD, le_log_iff_exp_le (by positivity)]
    linarith [exp_one_lt_d9]
  have pd : 0 < D := by linarith
  have p := exp_pos (D/4)
  have a := add_one_le_exp (D/4)
  have b : (exp (D/4)^2)^2 = 2+x := by
    rw [sq,sq,← exp_add,← exp_add,show D/4+D/4+(D/4+D/4)=D by ring,hD,exp_log (by positivity)]
  have c : 4000000*exp (D/4)^2 ≤ x := by
    have h : (4000000*exp (D/4)^2)^2 ≤ x^2 := by
      rw [mul_pow,b]
      nlinarith [mul_le_mul_of_nonneg_left hx px.le]
    nlinarith
  rw [eq]
  refine ⟨big,by positivity,?_,?_⟩
  · rw [div_le_iff₀ px];nlinarith [sq_nonneg (exp (D/4)-2)]
  · rw [div_le_div_iff₀ px p];nlinarith [mul_le_mul_of_nonneg_right a p.le]

theorem growth (hn : 0 < (n:ℝ)) (hl : 1 ≤ log n)
    (big : 10^50*(log n)^8 ≤ (n:ℝ)) (hs : 0 < s)
    (hd : 1 ≤ D) (hu : 1 ≤ u) (id : u*D = 4*log n)
    (hb : 0 < B) (bb : B ≤ 1000000*u^2)
    (eq : θ = 1000000*D/(n*s^2)) :
    64*(2*B*s)^4*n*θ^2 + 1024*(2*B*s)^4*((n:ℝ)/(10^40*u^7*s^2))*θ ≤ log n := by
  have pd : 0 < D := by linarith
  have pu : 0 < u := by linarith
  have b4 := pow_le_pow_left₀ hb.le bb 4
  have e1 : 64*(2*B*s)^4*n*θ^2 = 1024*10^12*B^4*D^2/n := by
    rw [eq]; field_simp; ring
  have e2 : 1024*(2*B*s)^4*((n:ℝ)/(10^40*u^7*s^2))*θ =
      16384*10^6*B^4*D/(10^40*u^7) := by
    rw [eq];field_simp;ring
  have a : 1024*10^12*B^4*D^2/n ≤ 1/2 := by
    rw [div_le_iff₀ hn]
    have b := mul_le_mul_of_nonneg_right b4 (sq_nonneg D)
    have c := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd (by decide : (2:ℕ) ≤ 8))
      (show 0 ≤ u^8 by positivity)
    have d := congrArg (fun t : ℝ => t^8) id
    linarith only [b,c,d,big,show 0 ≤ (log n)^8 by positivity]
  have b : 16384*10^6*B^4*D/(10^40*u^7) ≤ log n /2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right b4 pd.le,
      congrArg (fun t : ℝ => u^7*t) id,show 0 ≤ u^8*D by positivity]
  rw [e1,e2]
  linarith

#print axioms growth
#print axioms markOK
#print axioms largeN
end
end Matched.Center