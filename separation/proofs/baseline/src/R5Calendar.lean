import R5Tuner

namespace Review.Fine
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch Engine RoundBudget Filter
open scoped Classical
noncomputable section
variable {n J m K N T k l D : ℕ} {s e q g B H f y : ℝ}

theorem cycles (T k l D : ℕ) : cycle T k l D = T*(4097+l)+(T/D)*k := by
  induction T with
  | zero => simp [cycle]
  | succ T ih =>
    unfold cycle at *
    rw [sum_range_succ,ih,Nat.succ_div,Nat.add_mul,Nat.add_mul]
    by_cases h : D ∣ T+1
    · rw [if_pos h,if_pos (Nat.dvd_iff_mod_eq_zero.mp h)]
      omega
    rw [if_neg h,if_neg (mt Nat.dvd_iff_mod_eq_zero.mpr h)]
    omega

theorem calendar (_dp : 1 ≤ D) {A : ℕ} (bound : k ≤ l+D+A) :
    cycle T k l D ≤ T*(4098+2*l+A) := by
  rw [cycles]
  have t := Nat.mul_div_le T D
  have u : T/D ≤ T := Nat.div_le_self T D
  have b := Nat.mul_le_mul_left (T/D) bound
  rw [Nat.mul_add,Nat.mul_add] at b
  have c := Nat.mul_le_mul_right l u
  have d := Nat.mul_le_mul_right A u
  rw [Nat.mul_comm D] at t
  rw [show T*(4098+2*l+A) = T*(4097+l) + T*l+T+T*A by ring]
  omega

namespace Settings
variable (p : Settings n T B H q y)
include p
theorem label : RoundBudget.star (B*height n T) ≤ RoundBudget.star (W n T)+2 := by
  have h := star_mono (mul_le_mul p.wl p.hcap.2 (by linarith [p.gu] : 0 ≤ height n T) (by linarith [p.wp]))
  exact h.trans (by simpa [sq] using star_sq p.wp)

theorem labels :
    reviews n T B ≤ brief n T B y + period n T y + (RoundBudget.star B+4) := by
  have h : RoundBudget.star (rapid n T B y) ≤ RoundBudget.star (W n T)+2 :=
    (star_mono (min_le_left ..)).trans p.label
  have t : RoundBudget.star (rapid n T B y) ≤ RoundBudget.star B + RoundBudget.star y+4 := by
    have a := star_factor (by linarith [p.bn] : 1≤B) (one_le_pow₀ p.y1 (n:=2))
    have b := star_sq p.y1
    have c : RoundBudget.star (rapid n T B y) ≤ RoundBudget.star (B*y^2) :=
      star_mono (min_le_right ..)
    omega
  unfold brief period
  omega

theorem rank_q : RoundBudget.star q ≤ RoundBudget.star B + RoundBudget.star y+10 := by
  have bp : 1 ≤ B := by linarith [p.bn]
  have s := star_sq bp
  have u := star_sq p.y1
  have v := star_sq (one_le_pow₀ p.y1 (n:=2))
  have w := star_sq (one_le_pow₀ p.y1 (n:=4))
  rw [←pow_mul] at v w
  norm_num only [Nat.reduceMul] at v w
  rw [p.budget]
  exact (star_factor (one_le_pow₀ bp) (one_le_pow₀ p.y1)).trans (by omega)

theorem rank_w : RoundBudget.star (W n T) ≤ RoundBudget.star n+134 := by
  have np := p.np'
  have r : (T:ℝ) ≤ 65*n := p.tu.trans (mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_le p.nr (by norm_num : (1:ℝ)/2≤1)).trans_eq (rpow_one _))
    (by norm_num))
  have l : W n T ≤ 130*(n:ℝ)^2 := by
    unfold W
    apply (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity)) (Nat.cast_nonneg T)).trans
    nlinarith [mul_le_mul_of_nonneg_right r np.le]
  have a : RoundBudget.star 130 ≤ 130 := by
    rw [star_le]
    have e := tower_bound 130
    norm_num at e
    linarith
  apply (star_mono l).trans
  have u := star_sq p.nr
  exact (star_factor (by norm_num) (one_le_pow₀ p.nr)).trans (by omega)

theorem short_count :
    brief n T B y ≤ depth n q + RoundBudget.star B + 150 := by
  have a := p.rank_q
  have b := p.rank_w
  have c := p.label
  unfold brief reviews rapid depth
  rcases min_choice (B*height n T) (B*y^2) with r|r
  · rw [r];omega
  have v : RoundBudget.star y ≤ RoundBudget.star (B*y^2) :=
    star_mono ((le_self_pow₀ p.y1 (by decide : (2:ℕ) ≠ 0)).trans
      (le_mul_of_one_le_left (sq_nonneg _) (by linarith [p.bn])))
  rw [r];omega

theorem total_rounds :
    cycle T (reviews n T B) (brief n T B y) (period n T y) ≤
    T*((4500+3*RoundBudget.star B)*depth n q) := by
  have hd : 1 ≤ depth n q := by
    unfold depth; have := star_mono p.literal;omega
  have a := p.short_count
  have b := Nat.mul_le_mul_left (4500+3*RoundBudget.star B) hd
  have c := Nat.mul_le_mul_left 4500 hd
  have d := Nat.mul_le_mul_left (3*RoundBudget.star B) hd
  have e : 2*depth n q + 4402 ≤ 4500*depth n q := by omega
  rw [Nat.add_mul 4500]
  apply le_trans (calendar (by unfold period;omega) p.labels)
  exact Nat.mul_le_mul_left T (by omega)

#print axioms labels
#print axioms short_count
#print axioms total_rounds
end Settings
end
end Review.Fine

