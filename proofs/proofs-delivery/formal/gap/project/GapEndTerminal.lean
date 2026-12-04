import GapEndWeights
import GapEndMargin

/-! History-wise terminal certificate and deterministic row-weight drift.
The matrix can be real-valued; boundedness is used by the separate step lemma. -/
namespace Paper01.GapEnd
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem row_log_le (A : Board n) (t : ℝ) (h : Hist n) (i : Fin n) :
    Real.log (1-t)*rowScore A h i ≤ Real.log (ws A t h) := by
  have le : w A t h i ≤ ws A t h := single_le_sum
    (f:=w A t h) (fun j _ => (w_pos _ _ _ j).le) (mem_univ _)
  simpa only [w, Real.log_exp] using Real.log_le_log (w_pos A t h i) le

omit [NeZero n] in
theorem col_log_le (A : Board n) (t : ℝ) (h : Hist n) (j : Fin n) :
    Real.log (1+t)*colScore A h j ≤ Real.log (zs A t h) := by
  have le : z A t h j ≤ zs A t h := single_le_sum
    (f:=z A t h) (fun i _ => (z_pos _ _ _ i).le) (mem_univ _)
  simpa only [z, Real.log_exp] using Real.log_le_log (z_pos A t h j) le

omit [NeZero n] in
/-- The true row-minimizing value supplies a witness i at every prefix.
It controls the total available weight contraction on every path. -/
theorem weight_drift (A : Board n) {t v T : ℝ} (h : Hist n)
    (ht : 0 ≤ t) (ht' : t < 1) (i : Fin n) (hs : rowScore A h i ≤ T*v) :
    Real.log (ws A t [])-Real.log (ws A t h) ≤
      Real.log n + (-Real.log (1-t))*T*v := by
  have sign := Real.log_nonpos (by linarith : 0≤1-t) (by linarith : 1-t≤1)
  have th := mul_le_mul_of_nonpos_left hs sign
  rw [ws_nil]
  linarith only [th,row_log_le A t h i]

/-- A completed trajectory with a small product potential certifies
the full empirical gap to 1/log n. Here i,j are the extrema read out
from all played columns and rows respectively. -/
theorem terminal (A : Board n) {d t v T : ℝ} (h : Hist n) (i j : Fin n)
    (hx : 1 ≤ Real.log n) (hd : 1 ≤ d) (hv : v ≤ d/Real.log n)
    (hT : 2048*d*(Real.log n)^2 ≤ T) (ht : t=1/(100*d))
    (hl : rowScore A h i/T ≤ v) (hgood : phi A t h ≤ 12*(n:ℝ)^2) :
    colScore A h j/T - rowScore A h i/T ≤ 1/Real.log n := by
  have xn : 0 < Real.log n := by linarith
  have dn : 0 < d := by linarith
  have tp : 0 < T := lt_of_lt_of_le (by positivity) hT
  have np : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have good := Real.log_le_log (mul_pos (ws_pos A t h) (zs_pos A t h)) hgood
  rw [Real.log_mul (ws_pos A t h).ne' (zs_pos A t h).ne',
    Real.log_mul (by norm_num) (pow_pos np 2).ne', Real.log_pow] at good
  apply GapEndMargin.accuracy (t:=t) (a := -Real.log (1-t)) (b := Real.log (1+t))
    (W := Real.log (ws A t h)) (Z := Real.log (zs A t h))
    hx hd hv hT ht rfl rfl hl
  · calc _ = Real.log (1-t)*rowScore A h i := by field_simp
         _ ≤ _ := row_log_le A t h i
  · calc _ = Real.log (1+t)*colScore A h j := by field_simp
         _ ≤ _ := col_log_le A t h j
  · simpa only [Nat.cast_ofNat] using good

#print axioms weight_drift
#print axioms terminal
end
end Paper01.GapEnd
