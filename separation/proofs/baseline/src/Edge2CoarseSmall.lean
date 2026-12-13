import Edge2CoarseGrowth
import Edge2CoarseSpread

namespace Edge2.Coarse
open Real Filter
noncomputable section
variable {s : Rates} {n k d : ℕ} {p : ℝ}

theorem smoothSmall (hs : OK s) (hn : 0 < (n:ℝ)) (ht : 5 ≤ log n)
    (hk : (k:ℝ)*tension s ≤ log n/2) (large : 32*log n ≤ exp (log n/2)*s.e^2)
    (hp : (n:ℝ)*p/k ≤ 1/100) :
    smoothError n n k s p ≤ 1/20 + 1/100 := by
  have hd : 0 < drift s := zero_lt_one.trans_le (driftOne hs)
  have ha : |log (drift s)| ≤ tension s := by
    unfold tension
    linarith [abs_nonneg (log s.p),abs_nonneg (log (decay s))]
  have hD := (powSafe hd ha hk).2
  have e : exp (log n/2)*exp (log n/2) = n := by rw [← exp_add,add_halves,exp_log hn]
  have l : 2*log n ≤ (n:ℝ)*s.e^2/(16*drift s^k) := by
    rw [le_div_iff₀ (by positivity)]
    have z := mul_le_mul_of_nonneg_right large (exp_pos (log n/2)).le
    rw [mul_right_comm _ (s.e^2),e] at z
    linarith only [z,mul_le_mul_of_nonneg_left hD (show 0 ≤ log n by linarith)]
  unfold smoothError
  apply add_le_add _ hp
  conv_lhs => lhs; rw [← exp_log hn]
  rw [← exp_add,neg_mul,neg_div]
  apply RangeProof.expSmall
  linarith
theorem coverSmall (hs : OK s) (hn : 0 < (n:ℝ)) (ht : 5 ≤ log n)
    (hd : (d:ℝ)*tension s ≤ log (log n)/2)
    (large : 2*(log n)^2 ≤ exp (log n/2)) :
    coverError n n d s ≤ 1/20 := by
  have ha : |log s.p| ≤ tension s := by
    unfold tension
    linarith [abs_nonneg (log (drift s)),abs_nonneg (log (decay s))]
  have hl := Real.log_le_sub_one_of_pos (show 0 < log n by linarith)
  have he : (d:ℝ)*tension s ≤ log n/2 := by linarith
  have hp := (powSafe hs.hp.1 ha he).1
  have hpd := mul_le_mul_of_nonneg_left hp hn.le
  rw [show (n:ℝ) * exp (-(log n/2)) = exp (log n/2) by
    conv_lhs => lhs; rw [← exp_log hn]
    rw [← exp_add];congr 1;ring] at hpd
  have hd' : (d:ℝ) ≤ log n := by
    linarith [mul_le_mul_of_nonneg_left (tensionGe s) (Nat.cast_nonneg (α:=ℝ) d)]
  unfold coverError
  conv_lhs => lhs; lhs; rw [← exp_log hn]
  rw [← exp_nat_mul,← exp_add]
  apply RangeProof.expSmall
  nlinarith only [large,hpd,mul_le_mul_of_nonneg_right hd' (show 0 ≤ log n by linarith),
    show 5 ≤ (log n)^2 by nlinarith]
#print axioms smoothSmall
#print axioms coverSmall
end
end Edge2.Coarse