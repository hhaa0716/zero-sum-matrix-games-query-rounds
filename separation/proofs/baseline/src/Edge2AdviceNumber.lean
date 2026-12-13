import Edge2Balance
namespace Edge2.Advice
open Finset
open Real (exp log)
noncomputable section
variable {m N r l k : ℕ} {s p : ℝ}

theorem pick (hs : 0 < s) (hs' : s ≤ 1/48) (hl : (10:ℝ)^20 ≤ log N)
    (hk : (k:ℝ)^2*s^2 ≤ log N) (large : 1 < 32768*s^2*k) :
    ∃ (r l : ℕ), 0 < r ∧ r ≤ N ∧ 0 < l ∧ r*l ≤ N ∧
      1 ≤ 3*s*r ∧ 2*s*r ≤ 1 ∧ (N:ℝ) ≤ 2*log N*l := by
  have hn : 0 < N := by by_contra! h; norm_num [Nat.eq_zero_of_le_zero h] at hl
  have logN := Real.log_le_sub_one_of_pos (show 0 < (N:ℝ) by positivity)
  have big : 1 ≤ 32768^2*s^2*log N := by
    have e := pow_le_pow_left₀ zero_le_one large.le 2
    nlinarith only [e,mul_le_mul_of_nonneg_left hk (sq_nonneg s)]
  have hp : 0 < log N := by linarith
  have hp' : 1 ≤ 2*s*log N := by
    have sq : 1 ≤ (2*s*log N)^2 := by
      nlinarith only [big,mul_le_mul_of_nonneg_left hl
        (show 0 ≤ s^2*log N by positivity)]
    nlinarith [mul_pos hs hp]
  let r := ⌊1/(2*s)⌋₊
  have lo : (r:ℝ) ≤ 1/(2*s) := Nat.floor_le (by positivity)
  have hi : 1/(2*s) < (r:ℝ)+1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ (by positivity)] at lo
  rw [div_lt_iff₀ (by positivity)] at hi
  have hr : 0 < r := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero] at hi
    linarith
  have rle : (r:ℝ) ≤ log N := (mul_le_mul_iff_right₀ hs).mp (by linarith)
  have rn : r ≤ N := by exact_mod_cast (show (r:ℝ) ≤ N by linarith)
  let l := N/r
  have pl : 0 < l := Nat.div_pos rn hr
  have a : r*l ≤ N := Nat.mul_div_le N r
  have b : N < r*(l+1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self _)
  have c : (N:ℝ) ≤ r*(l+1:ℝ) := by exact_mod_cast b.le
  refine ⟨r,l,hr,rn,pl,a,by linarith,by linarith,?_⟩
  have l1 : 1 ≤ (l:ℝ) := by exact_mod_cast pl
  linarith only [c,mul_le_mul_of_nonneg_left l1 (Nat.cast_nonneg (α:=ℝ) r),
    mul_le_mul_of_nonneg_right rle (Nat.cast_nonneg (α:=ℝ) l)]

theorem aux {L s : ℝ} (hl : (10:ℝ)^20 ≤ L) (lb : 1 ≤ 32768^2*s^2*L) :
    96*L^2*exp (L/4) ≤ exp L * s^2 := by
  have pos : 0 < L := by linarith
  have h : 96*32768^2*L^3 ≤ exp (3*L/4) := by
    have bound : 96*32768^2*L^3 ≤ (3*L/16)^4 := by
      linarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ L^3 by positivity),
        show 0 ≤ L^3 by positivity]
    have high := pow_le_pow_left₀ (by positivity : 0 ≤ 3*L/16)
      (show 3*L/16 ≤ exp (3*L/16) by linarith [Real.add_one_le_exp (3*L/16)]) 4
    rw [← Real.exp_nat_mul] at high
    exact bound.trans (high.trans_eq (by push_cast;congr 1;ring))
  calc
    _ ≤ 96*L^2*exp (L/4)*(32768^2*s^2*L) := le_mul_of_one_le_right (by positivity) lb
    _ = (96*32768^2*L^3)*exp (L/4)*s^2 := by ring
    _ ≤ exp (3*L/4)*exp (L/4)*s^2 := by gcongr
    _ = exp L * s^2 := by rw [← Real.exp_add,show 3*L/4+L/4=L by ring]

theorem groupTiny (hn : 1000000 ≤ (N:ℝ)) (hl : (10:ℝ)^20 ≤ log N)
    (hm : (m:ℝ) ≤ N/4) (hs : 0 < s) (hs' : s ≤ 1/48)
    (hk : (k:ℝ)^2*s^2 ≤ log N) (large : 1 < 32768*s^2*k)
    (hr : r ≤ N) (hnl : (N:ℝ) ≤ 2*log N*l) :
    (r:ℝ)*(2 * m * exp (-(l:ℝ)*s^2/(16*drift s^k))) ≤ 1/100 := by
  have hn0 : 0 < (N:ℝ) := by linarith
  have big : 1 ≤ 32768^2*s^2*log N := by
    have e := pow_le_pow_left₀ zero_le_one large.le 2
    nlinarith only [e,mul_le_mul_of_nonneg_left hk (sq_nonneg s)]
  have h4 : drift s^k ≤ exp (log N/4) := by
    have e : drift s ≤ exp (342*s^2) := by
      unfold drift;linarith [Real.add_one_le_exp (342*s^2)]
    have b := pow_le_pow_left₀ (by unfold drift; positivity) e k
    rw [← Real.exp_nat_mul] at b
    refine b.trans (Real.exp_le_exp.mpr ?_)
    have h : (k:ℝ)^2*s^4 ≤ log N := by
      calc
        _ = (k:ℝ)^2*s^2*s^2 := by ring
        _ ≤ (k:ℝ)^2*s^2 := mul_le_of_le_one_right (by positivity) (by nlinarith)
        _ ≤ _ := hk
    have hL : 0 < log N := by linarith
    nlinarith only [h,mul_le_mul_of_nonneg_right hl hL.le,hL]
  have dp : 0 < drift s ^ k := by unfold drift;positivity
  have hL : 0 < log N := by linarith
  have expo : -(l:ℝ)*s^2/(16*drift s^k) ≤ -(3*log N) := by
    have e := aux hl big
    rw [Real.exp_log hn0] at e
    rw [div_le_iff₀ (by positivity)]
    apply (mul_le_mul_iff_right₀ hL).mp
    linarith only [e,mul_le_mul_of_nonneg_left h4 (sq_nonneg (log N)),
      mul_le_mul_of_nonneg_right hnl (sq_nonneg s)]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr expo) (by positivity)) (by positivity))
  rw [Real.exp_neg,show (3:ℝ)*log N = (↑(3:ℕ):ℝ)*log N by norm_num,
    Real.exp_nat_mul,Real.exp_log hn0]
  have hr' : (r:ℝ) ≤ N := by exact_mod_cast hr
  have h := mul_le_mul hr' hm (Nat.cast_nonneg m) hn0.le
  field_simp
  linarith only [h,mul_le_mul_of_nonneg_right hn (sq_nonneg (N:ℝ)),sq_nonneg (N:ℝ)]
#print axioms pick
#print axioms groupTiny
end
end Edge2.Advice