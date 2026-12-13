import Z3Cap
import Z3Moment

namespace Thin
open Batch2 Real BinaryReduction.FrontTwoBatch Finset
open scoped Classical
noncomputable section
variable {n M : ℕ} [NeZero n] {s : ℝ} (P : Param n M s)

omit [NeZero n] in
theorem discounted {t : ℕ} {a b c d w : ℝ} (hp : 0 < w) (hd : 0 ≤ d)
    (h : P.p*a+(1-P.p)*b ≤ exp (4*P.l^2/P.p)*c+d) :
    P.p*(a/(w*mult P (t+1)))+(1-P.p)*(b/(w*mult P (t+1))) ≤
      c/(w*mult P t)+d/w := by
  rw [←mul_div_assoc,←mul_div_assoc,←add_div]
  refine (div_le_div_of_nonneg_right h (mul_pos hp (mult_pos P _)).le).trans ?_
  rw [add_div]
  apply add_le_add
  · apply le_of_eq
    rw [mult_next]
    have := mult_pos P t
    have := exp_pos (4*P.l^2/P.p)
    field_simp
  · exact div_le_div_of_nonneg_left hd hp (le_mul_of_one_le_right hp.le (mult_one P _))

omit [NeZero n] in
theorem spare (P : Param n M s) (t : ℕ) :
    2*n/limit n M+2*n/limit n M+(M:ℝ)^4/(M:ℝ)^6+10*n*P.p/charge P+
      ((M:ℝ)-((t+1:ℕ):ℝ))/(64*M) ≤ ((M:ℝ)-t)/(64*M) := by
  have m := P.mp
  have n := P.np
  have p := P.hp
  unfold limit charge
  push_cast
  field_simp
  linarith [P.m]

omit [NeZero n] in
theorem two {a b c : ℝ} (ha : a ≤ c) (hb : b ≤ c) : P.p*a+(1-P.p)*b ≤ c := by
  linarith [mul_le_mul_of_nonneg_left ha P.hp.le,
    mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr P.pu)]

variable {P} {J t : ℕ} {x : Match P} {a : Grid n J}
omit [NeZero n] in
theorem pay (P : Param n M s) (x : Match P) (A : Board n) (c : Cell n)
    (e : ((active (see P x)).card:ℝ) ≤ 6*n*P.p) :
    P.p*((next P A x (c,true)).cost / charge P)+
      (1-P.p)*((next P A x (c,false)).cost / charge P) ≤
      x.cost / charge P + 10*n*P.p/charge P := by
  simp only [next,Nat.cast_add]
  rw [←mul_div_assoc,←mul_div_assoc,←add_div,←add_div]
  exact div_le_div_of_nonneg_right (by linarith [cost_one (P:=P) (see P x) c e]) P.cp.le

set_option maxHeartbeats 800000 in
theorem Reach.spend (r : Reach P (board a) t x) (h : 0<J) (ht : t≤M)
    (b : raw P t x < 1) (alive : ¬ x.dead) (cv : Covers P (board a) x.seed) (c : Cell n) :
    P.p*raw P (t+1) (next P (board a) x (c,true)) +
      (1-P.p)*raw P (t+1) (next P (board a) x (c,false)) ≤
      raw P t x + P.η / limit n M * (∑ i, gain (board a) c i * mass (see P x) i) := by
  obtain ⟨small,act⟩ := r.enough h ht b alive cv
  have w := div_le_div_of_nonneg_right
    (two P (r.wt_up h c true) (r.wt_up h c false)) P.lp.le
  have e := discounted P (t:=t) P.lp (by positivity) (err_up P x a h c)
  have g := discounted P (t:=t) (show 0 < (M:ℝ)^6 by have := P.mp; positivity)
    (by positivity) (r.neg_up h c small)
  have q := pay P x (board a) c act
  have z := spare P t
  unfold raw
  simp only [div_eq_mul_inv] at w e g q z ⊢
  linarith only [w,e,g,q,z]

#print axioms Reach.spend
#print axioms discounted
end
end Thin

