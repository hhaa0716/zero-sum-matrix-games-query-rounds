import GapTierCost
import GapTierLevels
import GapTierPilotScale

/-! Explicit margins in the two posterior noise tests and the joint
failure budget of a threshold run. The variable `M` counts tested thresholds. -/
namespace Paper01.GapTierRisk
noncomputable section

theorem posterior {x y B T k : ℝ} (hx : 0 < x) (hB : 1 ≤ B)
    (hT : 32*x/B ≤ T) (hy : 6*y ≤ x) (hk : 8192*x^2*B ≤ k) :
    x + T*((256*x*B)^2/(8*k) + Real.log 2) + Real.log (1/Real.exp (-6*y)) ≤
      (256*x*B)*T/(32*x) := by
  have hbp : 0 < B := by linarith
  have hkp : 0 < k := lt_of_lt_of_le (by positivity) hk
  have htp : 0 < T := lt_of_lt_of_le (by positivity) hT
  have htb := (div_le_iff₀ hbp).mp hT
  have hv : (256*x*B)^2/(8*k) ≤ B := by
    apply (div_le_iff₀ (by positivity : 0 < 8*k)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hk hbp.le]
  have hl : Real.log 2 ≤ B := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hm : T * ((256*x*B)^2/(8*k) + Real.log 2) ≤ T*(B+B) :=
    mul_le_mul_of_nonneg_left (add_le_add hv hl) htp.le
  rw [one_div, Real.log_inv, Real.log_exp]
  have hright : (256*x*B)*T/(32*x) = 8*(T*B) := by field_simp; ring
  rw [hright]
  nlinarith only [htb, hy, hm, mul_pos htp hbp]

theorem union_bound {x y Bnd D T M : ℝ} (hx : 1 ≤ x) (hK : 1 ≤ Bnd)
    (hy : y = Real.log x) (hyx : y ≤ x) (hlarge : 100*(Bnd+1)^2 ≤ x)
    (_hd0 : 0 ≤ D) (hd : D ≤ 5*y) (ht0 : 0 ≤ T) (ht : T ≤ 2*Bnd*x)
    (hm0 : 0 < M) (hm : M ≤ 2*Bnd*x) :
    2*D*T*Real.exp (-6*y) + 2*Real.exp (-6*y) ≤ 1/(12*M) := by
  have hxp : 0 < x := by linarith
  have hcoef : 24*Bnd ≤ x := by nlinarith only [hlarge,hK,sq_nonneg Bnd]
  have h2x : 2 ≤ x := by linarith
  have hs : 2*D*T ≤ x^3 := by
    calc
      _ ≤ 2*(5*x)*(2*Bnd*x) := by gcongr; linarith
      _ = (20*Bnd)*x^2 := by ring
      _ ≤ x*x^2 := by gcongr; linarith
      _ = _ := by ring
  have hM : 12*M ≤ x^2 := by
    calc
      _ ≤ 12*(2*Bnd*x) := by gcongr
      _ = (24*Bnd)*x := by ring
      _ ≤ x*x := by gcongr
      _ = _ := by ring
  have h3 : 2 ≤ x^3 := by
    have t := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h2x 3
    norm_num at t; linarith
  have hscaled : (2*D*T+2)*(12*M) ≤ x^6 := by
    calc
      _ ≤ (2*x^3)*x^2 := mul_le_mul (by linarith) hM (by positivity) (by positivity)
      _ = 2*x^5 := by ring
      _ ≤ x*x^5 := by gcongr
      _ = _ := by ring
  have he : Real.exp (-6*y) = 1/x^6 := by
    rw [show (-6*y) = -((6:ℕ)*y) by push_cast; ring, Real.exp_neg, Real.exp_nat_mul, hy,
      Real.exp_log hxp, one_div]
  rw [he]
  calc
    _ = (2*D*T+2)/x^6 := by ring
    _ ≤ 1/(12*M) := (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa using hscaled)

/-- Once neither of the two posterior tests is exceptional, the total noise
plus the full feasible-center charge cannot cover all threshold margins. -/
theorem exclusion {x B T r c S : ℝ} (hx : 0 < x) (hB : 1 ≤ B)
    (hT : 32*x/B ≤ T) (hr : r ≤ T/(32*x)) (hc : c ≤ T/(32*x))
    (hS : S ≤ 2*x) : r+c+(2*(1/x/4)/B)*S < T*(1/x/4) := by
  have hbp : 0 < B := by linarith
  have htp : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hp := mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ 2*(1/x/4)/B)
  have hb : (2*(1/x/4)/B)*(2*x) = 1/B := by field_simp; norm_num
  rw [hb] at hp
  have hbb : 1/B ≤ T/(32*x) := by
    apply (div_le_div_iff₀ hbp (by positivity)).mpr
    linarith [(div_le_iff₀ hbp).mp hT]
  have hpos : 0 < T/(32*x) := by positivity
  have he : T*(1/x/4) = 8*(T/(32*x)) := by ring
  rw [he]
  linarith

#print axioms exclusion
#print axioms posterior
#print axioms union_bound
end
end Paper01.GapTierRisk
