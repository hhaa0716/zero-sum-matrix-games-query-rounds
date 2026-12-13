import M5Pool

namespace Review.Scan
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch Engine
open scoped Classical
noncomputable section
variable {n J m K N T t : ℕ} {s e q W H : ℝ}

open Filter
variable {α : ℝ}

namespace Pool
variable (p : Pool n T α)
include p
theorem room :
    (⌈quota n⌉₊+2:ℝ)+(threshold n T α+n/(Fine.W n T)^2) ≤ Fine.slots n := by
  have v : ⌈quota n⌉₊ < quota n+1 := Nat.ceil_lt_add_one (by linarith [p.count.1])
  linarith [p.count.1,p.count.2,p.cap.1,p.cap.2]

theorem prob :
    1/(n:ℝ)+reserve n (size n T) T (Fine.W n T) ≤ 4010/log n := by
  let W := Fine.W n T
  have np := p.np
  have lp := p.lp
  have w : 1 ≤ W := p.wl1.le
  have wp := zero_lt_one.trans_le w
  have u : 1/(n:ℝ) ≤ 1/log n :=
    one_div_le_one_div_of_le lp (by linarith [log_le_sub_one_of_pos np])
  have v : 2*n/(n:ℝ)^4 ≤ 2*(1/log n) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left u (by norm_num))
    field_simp
    exact one_le_pow₀ p.nr
  have g : (T:ℝ) ≤ W := (le_mul_of_one_le_right (by positivity) (by linarith [p.lg] : 1≤log n)).trans p.wl
  have r : 2/W^4+T*price W ≤ 5/log n := by
    unfold price
    field_simp
    have e : 2+T*3 ≤ 5*W := by linarith
    have d := mul_le_mul e p.lgW lp.le (by positivity)
    have l : W^2 ≤ W^4 := pow_le_pow_right₀ w (by decide)
    linarith only [l,d]
  have b := cheap (by linarith [p.lg]) p.nr p.high p.ht p.upperT
  change 1/(n:ℝ)+(2*n/(n:ℝ)^4+2/W^4+T*(stageRisk n (size n T)+price W)) ≤ 4010/log n
  simp only [div_eq_mul_inv] at u v r b ⊢
  linarith only [u,v,r,b,inv_pos.mpr lp]

theorem sampleCost :
    (samples (Fine.W n T) T:ℝ) ≤ 257*T*log (Fine.W n T) := by
  have l : 1 ≤ log (Fine.W n T) := by
    rw [le_log_iff_exp_le (zero_lt_one.trans p.wl1)]
    linarith [p.lgW,p.lg,Real.exp_one_lt_d9]
  have c : 1 ≤ T*log (Fine.W n T) := one_le_mul_of_one_le_of_one_le p.tr l
  have e : (samples (Fine.W n T) T:ℝ) < 256*T*log (Fine.W n T)+1 :=
    Nat.ceil_lt_add_one (by linarith)
  linarith

theorem workLight :
    stageCost n T (size n T) (Fine.slots n) ≤ 8000*n*T := by
  have l := p.lp
  have c : (Fine.slots n:ℝ)*log n ≤ n := (le_div_iff₀ l).mp (Nat.floor_le (by positivity))
  have m := p.kuu
  have u : log n ≤ n := by linarith [log_le_sub_one_of_pos p.np]
  unfold stageCost
  linarith only [mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ (Fine.slots n:ℝ)+1),
    mul_le_mul_of_nonneg_right c (Nat.cast_nonneg (α:=ℝ) T),
    mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α:=ℝ) T),
    show 0≤(n:ℝ)*T by positivity]

theorem workFull (J : ℕ) :
    T*per (none n J (size n T)) T (2*n) (Fine.W n T) ∅ ≤
      10000*n*T^2*log (2*n:ℝ) := by
  have lp := p.lp
  have t : 0 < (T:ℝ) := by linarith [p.tr]
  have v : 2*(n:ℝ)+1 ≤ 3*n := by linarith [p.nr]
  have a : stageCost n T (size n T) (2*n) ≤ 10000*n*T*log n := by
    unfold stageCost;push_cast
    have g := mul_le_mul v p.kuu (Nat.cast_nonneg _) (by positivity)
    linarith only [g,mul_le_mul_of_nonneg_left p.lg (by positivity : 0 ≤ (n:ℝ)*T),
      show 0 ≤ (n:ℝ)*T by positivity]
  simp only [per,none,card_empty,Nat.cast_zero,mul_zero,add_zero]
  apply (mul_le_mul_of_nonneg_left a t.le).trans
  rw [log_mul (by norm_num) p.np.ne']
  linarith only [mul_nonneg (by positivity : 0≤(n:ℝ)*T^2) (log_nonneg (by norm_num : (1:ℝ)≤2))]

theorem workAll (J : ℕ) :
    T*per (none n J (size n T)) T (Fine.slots n) (Fine.W n T) univ ≤
      9000*n*T^2*log (Fine.W n T) := by
  have v : 1 ≤ log (Fine.W n T) := by
    rw [le_log_iff_exp_le (zero_lt_one.trans p.wl1)]
    linarith [p.lgW,p.lg,Real.exp_one_lt_d9]
  simp only [per,none,card_univ,Label,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat,add_zero]
  linarith only [mul_le_mul_of_nonneg_left p.workLight (Nat.cast_nonneg (α:=ℝ) T),
    mul_le_mul_of_nonneg_left p.sampleCost (by positivity : 0 ≤ (n:ℝ)*T),
    mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ (n:ℝ)*T^2),
    show 0≤(n:ℝ)*T^2 by positivity]

#print axioms room
#print axioms prob
#print axioms workAll
#print axioms workFull
end Pool
end
end Review.Scan
