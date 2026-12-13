import Edge2Counts
import Edge2HullLaw
import Edge2SmoothLaw

namespace Edge2
open Finset Filter
open Real (exp log)
noncomputable section
variable {n m k : ℕ} {s p : ℝ}

theorem hullSmall (hn : 1000000 ≤ (n:ℝ)) (hm : (m:ℝ) ≤ n/4)
    (hp : (m:ℝ)*p/k ≤ 1/100) (fine : 32768*s^2*k ≤ 1) :
    hullError m n k s p ≤ 1/20 := by
  have h1 : ((1+256*s^2)^n)^k ≤ exp ((n:ℝ)/128) := by
    have b : 1+256*s^2 ≤ exp (256*s^2) := by linarith [Real.add_one_le_exp (256*s^2)]
    have h := pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) b n) k
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul] at h
    apply h.trans
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left fine (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
  have h2 : (2:ℝ)^m ≤ exp (3*(n:ℝ)/16) := by
    rw [← Real.exp_log (show (0:ℝ)<2 by norm_num),← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    nlinarith [Real.log_two_lt_d9,show 0 ≤ (m:ℝ) by positivity]
  have h3 : (3/4:ℝ)^n ≤ exp (-(n:ℝ)/4) := by
    have b : (3/4:ℝ) ≤ exp (-(1/4)) := by linarith [Real.add_one_le_exp (-(1/4))]
    have h := pow_le_pow_left₀ (by norm_num) b n
    rw [← Real.exp_nat_mul] at h
    exact h.trans_eq (by congr 1;ring)
  have h4 := (fairSimple m n).trans
    (mul_le_mul h2 h3 (by positivity) (Real.exp_pos _).le)
  have h5 := mul_le_mul h1 h4 (by unfold fairError;positivity) (Real.exp_pos _).le
  rw [← Real.exp_add,← Real.exp_add] at h5
  have lim : exp ((n:ℝ)/128+(3*n/16+(-(n:ℝ)/4))) ≤ (1/100:ℝ)^2 := by
    rw [show (n:ℝ)/128+(3*n/16+(-(n:ℝ)/4)) = -(7*n/128) by ring,
      Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (7*n/128)]
  have sq := Real.sqrt_le_iff.mpr ⟨(by norm_num : (0:ℝ) ≤ 1/100),h5.trans lim⟩
  unfold hullError
  linarith

private theorem smoothAux {L s : ℝ} (hl : (10:ℝ)^15 ≤ L)
    (lb : 1 ≤ 32768^2*s^2*L) : 48*L*exp (L/4) ≤ exp L * s^2 := by
  have pos : 0 < L := by linarith
  have h : 48*32768^2*L^2 ≤ exp (L/4)^3 := by
    have bound : 48*32768^2*L^2 ≤ (L/4)^3 := by
      nlinarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg L),sq_nonneg L]
    exact bound.trans (pow_le_pow_left₀ (by positivity)
      (by linarith [Real.add_one_le_exp (L/4)]) _)
  calc
    _ ≤ 48*L*exp (L/4)*(32768^2*s^2*L) := le_mul_of_one_le_right (by positivity) lb
    _ = (48*32768^2*L^2)*exp (L/4)*s^2 := by ring
    _ ≤ exp (L/4)^3*exp (L/4)*s^2 := by gcongr
    _ = exp L * s^2 := by
      rw [← pow_succ,← Real.exp_nat_mul]
      push_cast
      rw [show 4*(L/4)=L by ring]

theorem smoothSmall (hn : 1000000 ≤ (n:ℝ)) (hl : (10:ℝ)^15 ≤ log n)
    (hm : (m:ℝ) ≤ n/4) (hs : 0 < s) (hs' : s ≤ 1/48)
    (hk : (k:ℝ)^2*s^2 ≤ log n) (hp : (m:ℝ)*p/k ≤ 1/100)
    (coarse : 1 < 32768*s^2*k) :
    smoothError m n k s p ≤ 1/20 := by
  have hn0 : 0 < (n:ℝ) := by linarith
  have big : 1 ≤ 32768^2*s^2*log n := by
    have e := pow_le_pow_left₀ zero_le_one coarse.le 2
    nlinarith only [e,mul_le_mul_of_nonneg_left hk (sq_nonneg s)]
  have h4 : drift s^k ≤ exp (log n/4) := by
    have e : drift s ≤ exp (342*s^2) := by
      unfold drift;linarith [Real.add_one_le_exp (342*s^2)]
    have b := pow_le_pow_left₀ (by unfold drift; positivity) e k
    rw [← Real.exp_nat_mul] at b
    refine b.trans (Real.exp_le_exp.mpr ?_)
    have h : (k:ℝ)^2*s^4 ≤ log n := by
      calc
        _ = (k:ℝ)^2*s^2*s^2 := by ring
        _ ≤ (k:ℝ)^2*s^2 := mul_le_of_le_one_right (by positivity) (by nlinarith)
        _ ≤ _ := hk
    have hL : 0 < log n := by linarith
    nlinarith only [h,mul_le_mul_of_nonneg_right hl hL.le,hL]
  have dp : 0 < drift s ^ k := by unfold drift;positivity
  have expo : -(n:ℝ)*s^2/(16*drift s^k) ≤ -(3*log n) := by
    have e := smoothAux hl big
    rw [Real.exp_log hn0] at e
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [e,mul_le_mul_of_nonneg_left h4 (show 0 ≤ log n by linarith)]
  have tiny : 2 * (m:ℝ) * exp (-(n:ℝ)*s^2/(16*drift s^k)) ≤ 1/100 := by
    apply le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr expo) (by positivity))
    rw [Real.exp_neg,show (3:ℝ)*log n = (↑(3:ℕ):ℝ)*log n by norm_num,
      Real.exp_nat_mul,Real.exp_log hn0,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    have b := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1000000) hn 2
    nlinarith only [mul_le_mul_of_nonneg_right b hn0.le, hm,hn0]
  unfold smoothError
  linarith

theorem balanceNumeric : ∀ᶠ n : ℕ in atTop, ∀ (m k : ℕ) (s p : ℝ),
    0 < k → (m:ℝ) ≤ n/4 → 0 < s → s ≤ 1/48 →
    (k:ℝ)^2 * s^2 ≤ log n → (m:ℝ)*p/k ≤ 1/100 →
    min (hullError m n k s p) (smoothError m n k s p) ≤ 1/20 := by
  have tend : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tend.eventually (eventually_ge_atTop ((10:ℝ)^15)),
    eventually_ge_atTop (1000000:ℕ)] with n hl hn
  have hn' : 1000000 ≤ (n:ℝ) := by exact_mod_cast hn
  intro m k s p _ hm hs hs' hk hp
  by_cases fine : 32768*s^2*k ≤ 1
  · exact (min_le_left _ _).trans (hullSmall hn' hm hp fine)
  · exact (min_le_right _ _).trans (smoothSmall hn' hl hm hs hs' hk hp (lt_of_not_ge fine))

#print axioms balanceNumeric
end
end Edge2
