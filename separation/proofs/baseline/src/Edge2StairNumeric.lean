import Edge2StairDepth
import Edge2StairTerminal
import Edge2CoarseSmall

namespace Edge2.Coarse.Stair
open Real Filter
noncomputable section
variable {n k D : ℕ} {r : Rates} {p u v : ℝ}

theorem tiny (hr : OK r) (hn : 0 < (n:ℝ)) (hL : 2000 ≤ log n)
    (hd : (D:ℝ)*tension r ≤ log (log n)/4) :
    error n n D r ≤ 1/20 := by
  have hp : 0 < log n := by linarith
  have hh : log n/6 ≤ exp (log n/6) := by linarith [add_one_le_exp (log n/6)]
  have hc := pow_le_pow_left₀ (by positivity) hh 3
  rw [← exp_nat_mul,show (↑(3:ℕ):ℝ)*(log n/6)=log n/2 by push_cast;ring] at hc
  have large : 8*(log n)^2 ≤ exp (log n/2) := by
    linarith only [hc,mul_le_mul_of_nonneg_right hL (sq_nonneg (log n)),sq_nonneg (log n)]
  have ha : |log r.p| ≤ tension r := by
    unfold tension
    linarith [abs_nonneg (log (drift r)),abs_nonneg (log (decay r))]
  have hl := Real.log_le_sub_one_of_pos hp
  have he : (D:ℝ)*tension r ≤ log n/2 := by linarith
  have hp' := (powSafe hr.hp.1 ha he).1
  have hpd := mul_le_mul_of_nonneg_left hp' hn.le
  rw [show (n:ℝ) * exp (-(log n/2)) = exp (log n/2) by
    conv_lhs => lhs; rw [← exp_log hn]
    rw [← exp_add];congr 1;ring] at hpd
  have hd' : (D:ℝ) ≤ log n := by
    linarith [mul_le_mul_of_nonneg_left (tensionGe r) (Nat.cast_nonneg (α:=ℝ) D)]
  unfold error
  conv_lhs => lhs; lhs; rw [← exp_log hn]
  rw [← exp_nat_mul,← exp_add]
  apply RangeProof.expSmall
  linarith only [large,hpd,mul_le_mul_of_nonneg_right hd' hp.le,
    show 5 ≤ (log n)^2 by nlinarith]

theorem allowed (hr : OK r) (hg : r.q*(1-v)>u)
    (hn : 0 < (n:ℝ)) (hk : 0 < (k:ℝ)) (hkn : (k:ℝ) ≤ n)
    (hL : log n ≤ 4*tension r*k) (hb : (D:ℝ)*tension r ≤ log (log n)/4)
    (ht : 0 < log n) (hl : 16000*tension r/(r.q*(1-v)-u) ≤ exp (log (log n)/2)) :
    ∃ p : ℝ, Strict p ∧ (n:ℝ)*p/k ≤ 1/100 ∧ loss r p u v n D ≤ 1/20 := by
  let p := (k:ℝ)/(100*n)
  have hp : 0 < p := by unfold p;positivity
  have hp' : p < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have eg : 0 < r.q*(1-v)-u := sub_pos.mpr hg
  have ea : 0 < tension r := by linarith [tensionGe r]
  refine ⟨p,⟨hp,hp'⟩,le_of_eq (by unfold p;field_simp),?_⟩
  have logdec : |log (decay r)| ≤ tension r := by
    unfold tension
    linarith [abs_nonneg (log (drift r)),abs_nonneg (log r.p)]
  have logp : |log r.p| ≤ tension r := by
    unfold tension
    linarith [abs_nonneg (log (drift r)),abs_nonneg (log (decay r))]
  have bound : (D:ℝ)*tension r ≤ log (log n)/2/2 := by linarith
  have de := (powSafe (decayOk hr).1 logdec bound).1
  have pe := (powSafe hr.hp.1 logp bound).1
  have prod := mul_le_mul pe de (exp_pos _).le (pow_pos hr.hp.1 D).le
  rw [← Real.exp_add,show -(log (log n)/2/2) + -(log (log n)/2/2) = -(log (log n)/2) by ring] at prod
  rw [div_le_iff₀ eg] at hl
  have step1 := mul_le_mul_of_nonneg_right hL (exp_pos (-(log (log n)/2))).le
  rw [show log n * exp (-(log (log n)/2)) = exp (log (log n)/2) by
    conv_lhs => lhs; rw [← exp_log ht]
    rw [← exp_add];congr 1;ring] at step1
  have st : 16000*tension r ≤ 4*tension r*k*(r.p^D*decay r^D)*(r.q*(1-v)-u) :=
    hl.trans (mul_le_mul_of_nonneg_right (step1.trans (mul_le_mul_of_nonneg_left prod
      (by positivity))) eg.le)
  have h : 4000 ≤ (k:ℝ)*r.p^D*decay r^D*(r.q*(1-v)-u) :=
    (mul_le_mul_iff_right₀ ea).mp (by linarith)
  apply RangeProof.expSmall
  unfold hazard p
  field_simp
  linarith
#print axioms allowed
#print axioms tiny
end
end Edge2.Coarse.Stair