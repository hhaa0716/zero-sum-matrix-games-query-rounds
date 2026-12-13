import R5Tuner

namespace Review.Fine
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch Engine RoundBudget Filter
open scoped Classical
noncomputable section
variable {n J m K N T k l D : ℕ} {s e q g B H f y : ℝ}

namespace Settings
variable (p : Settings n T B H q y)
include p

theorem slow_price :
    B*(p.custom.high*T*H) ≤ 12288 ∧
    B*T*(p.custom.c*Engine.stageCost n T (size n T) (slots n)) ≤ 8000 ∧
    B*T*(2*n*p.custom.low) ≤ 2048 ∧ B*T*(2*n*(p.custom.c*p.custom.m)) ≤ 4 := by
  have bp := p.bp
  have hp : 0<H := by linarith [p.hp]
  have lp := p.tune.lp
  have b := p.tune.bl
  obtain ⟨_,_,_,d⟩ := p.small_cost
  obtain ⟨a,g,h,_⟩ := p.high_cost
  refine ⟨le_trans ?_ d,le_trans ?_ a,le_trans ?_ g,le_trans ?_ h⟩
  · unfold Tuning.high
    change B*(3072*p.custom.c*T*p.tune.L*T*H) ≤ _
    gcongr
    exact p.less
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_right p.less (by unfold stageCost;positivity)
  · unfold Tuning.low
    change B*T*(2*n*(1024*p.custom.c*T*p.tune.b)) ≤ _
    gcongr
    exact p.less
  · change B*T*(2*n*(p.custom.c*p.tune.m)) ≤ _
    gcongr
    exact p.less

theorem rapid_price :
    B*T*(2*n*(1024*p.custom.c*(period n T y:ℝ)^2*rapid n T B y)) ≤ 8192 ∧
    B*(3072*p.custom.c*(period n T y:ℝ)^2*p.custom.L*T*H) ≤ 49152 := by
  have bp := p.bp
  have yp := p.yp
  have np := p.np'
  have hp : 0<H := by linarith [p.hp]
  have xp : 0 < log (n:ℝ) := by linarith [p.lp]
  have lp : 0 < B*height n T := p.tune.lp
  have sqp := pow_le_pow_left₀ (Nat.cast_nonneg _) p.period_y 2
  let D := (period n T y:ℝ)
  have t : (T:ℝ)*D^2 ≤ y^4*(2*y)^2 := mul_le_mul p.yT sqp (sq_nonneg _) (by positivity)
  have a := mul_le_mul t (show rapid n T B y ≤ B*y^2 from min_le_right ..)
    (p.custom.bl.le.trans p.growth.1) (by positivity)
  have x : (T:ℝ)*D^2*(B*height n T)*H ≤ 16*y^8*(n:ℝ) := by
    have v := pow_le_pow_right₀ p.y1 (by decide : 6≤8)
    have u := mul_le_mul_of_nonneg_right p.hcap.1 (mul_pos bp hp).le
    have w : (B*height n T)*H ≤ 4*n := by linarith only [u,p.small]
    have z : (T:ℝ)*D^2 ≤ 4*y^8 := by linarith only [v,t]
    rw [mul_assoc ((T:ℝ)*D^2)]
    exact (mul_le_mul z w (mul_nonneg lp.le hp.le) (by positivity)).trans_eq (by ring)
  have c : p.custom.c = 1/((n:ℝ)*(B^2*y^8)) := by simp only [custom,p.budget]
  change B*T*(2*n*(1024*p.custom.c*D^2*rapid n T B y)) ≤ 8192 ∧
    B*(3072*p.custom.c*D^2*(B*height n T)*T*H) ≤ 49152
  rw [c]
  constructor
  · field_simp
    linarith only [a]
  · field_simp
    linarith only [x, mul_le_mul_of_nonneg_right (by linarith [p.bn] : 1≤B)
      (by unfold D height;positivity : 0 ≤ (T:ℝ)*D^2*height n T*H)]

theorem rapid_tail :
    B*T*(2*(2*(period n T y:ℝ)*shrink (rapid n T B y))) ≤ 8 := by
  have bp := p.bp
  have yp := p.yp
  have wp : 0 < W n T := by linarith [p.wp]
  let D := (period n T y:ℝ)
  suffices B*T*D ≤ 2*exp (2*rapid n T B y) by
    rw [shrink,neg_mul,exp_neg]
    change B*T*(2*(2*D*_)) ≤ _
    field_simp
    linarith
  unfold rapid
  rcases min_choice (B*height n T) (B*y^2) with e|e
  · rw [e]
    have v : B*(W n T)^2 ≤ exp (2*(B*height n T)) := by
      rw [←log_le_log_iff (by positivity) (exp_pos _),log_mul bp.ne' (by positivity),
        log_exp,log_pow]
      push_cast
      have r : log (W n T) ≤ height n T := Nat.le_ceil _
      linarith only [log_le_log bp p.wl,r,mul_le_mul_of_nonneg_left r bp.le,p.logw,
        mul_le_mul_of_nonneg_right p.bn p.logw]
    have u : (T:ℝ)*D ≤ W n T*(2*W n T) :=
      mul_le_mul p.tw p.period_w (Nat.cast_nonneg _) wp.le
    linarith only [v,mul_le_mul_of_nonneg_left u bp.le]
  · rw [e]
    have v : B*y^5 ≤ exp (2*(B*y^2)) := by
      rw [←log_le_log_iff (by positivity) (exp_pos _),log_mul bp.ne' (by positivity),
        log_exp,log_pow]
      push_cast
      have w := mul_le_mul_of_nonneg_left (one_le_pow₀ p.y1 (n:=2)) bp.le
      have a := mul_le_mul_of_nonneg_right p.bn (sq_nonneg y)
      nlinarith only [w,a,p.y1,log_le_sub_one_of_pos bp,log_le_sub_one_of_pos yp]
    have u : (T:ℝ)*D ≤ y^4*(2*y) := mul_le_mul p.yT p.period_y (Nat.cast_nonneg _) (by positivity)
    linarith only [v,mul_le_mul_of_nonneg_left u bp.le]

#print axioms slow_price
#print axioms rapid_price
#print axioms rapid_tail
end Settings
end
end Review.Fine

