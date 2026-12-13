import R5Draw
import R5Space

namespace RoundBudget
open Real Paper01 Filter Paper01.FrontUpperParameters Paper01.FrontUpperSetup
open scoped Classical
noncomputable section
variable {n R : ℕ} {s q a b δ ξ : ℝ}

open Upper FrontQueryRate
theorem cube_le (hn : (10:ℝ)^20 ≤ log (n:ℝ))
    (he : 300 ≤ log (log n)) (hn6 : 6 < (n:ℝ)) : (log (n:ℝ))^3 ≤ n := by
  have np : 0<(n:ℝ) := by linarith
  have xp : 0 < log (n:ℝ) := by linarith
  rw [←log_le_log_iff (by positivity) np,log_pow]
  push_cast
  nlinarith only [he,logs_small he xp,sq_nonneg (log (log (n:ℝ)))]

theorem grid_condition (hn : (10:ℝ)^20 ≤ log (n:ℝ))
    (he : 300 ≤ log (log n)) (hn6 : 6 < (n:ℝ))
    (hs : 0<s) (hs1 : s≤1) (sN : 1 ≤ s*log n) (sb : s≤b) (b1 : b≤1) :
    (gridSize s:ℝ) ≤ 4*log n ∧
    (steps b s:ℝ) ≤ 800*log n ∧
    max 1 (-log (xi b s)) ≤ log n := by
  have x1 : 1≤log (n:ℝ) := by linarith
  have b0 : 0<b := hs.trans_le sb
  have gc : (gridSize s:ℝ) ≤ 4*log n := by
    unfold gridSize FrontGridRate.intervals
    rw [Nat.cast_add,Nat.cast_one]
    have a : 2/s ≤ 2*log n := (div_le_iff₀ hs).mpr (by linarith)
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 2/s by positivity)]
  have rt : s ≤ √(b*s) := (Real.le_sqrt hs.le (by positivity)).mpr
    (by rw [sq];exact mul_le_mul_of_nonneg_right sb hs.le)
  have sc : (steps b s:ℝ) ≤ 800*log n := by
    have r := FrontGridRate.rounds_le b0 b1 hs hs1
    have v := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 774) hs rt
    have y : 774/s ≤ 774*log n := (div_le_iff₀ hs).mpr (by linarith)
    change (↑(2*steps b s:ℕ):ℝ) ≤ _ at r
    push_cast at r
    linarith [Nat.cast_nonneg (α:=ℝ) (steps b s)]
  refine ⟨gc,sc,max_le x1 ?_⟩
  have i : (xi b s)⁻¹ ≤ (n:ℝ) := by
    unfold xi
    rw [one_div,inv_inv]
    apply le_trans _ (cube_le hn he hn6)
    have v := mul_le_mul (by linarith : (gridSize s:ℝ)+1 ≤ 5*log n)
      (by linarith : (steps b s:ℝ)+1 ≤ 801*log n) (by positivity) (by positivity)
    have w := mul_le_mul_of_nonneg_right hn (sq_nonneg (log (n:ℝ)))
    linarith only [v,w,sq_nonneg (log (n:ℝ))]
  rw [←log_inv]
  exact log_le_log (inv_pos.mpr (xi_pos b s)) i

theorem draw_size (hn : (10:ℝ)^20 ≤ log (n:ℝ)) (hn6 : 6 < (n:ℝ))
    (hs : 0<s) (sN : 1 ≤ s*log n)
    (hb : 0≤b) (b1 : b≤1) (hl : max 1 (-log ξ) ≤ log n) :
    (draws n b (delta s) ξ:ℝ) ≤ (n:ℝ)^b * (log n)^6 ∧
    (DrawCounts.empiricalDraws n (delta s) ξ:ℝ) ≤ (log n)^5 := by
  have h4 : (4:ℝ) ≤ n := by linarith
  have d := draw_bounds (delta_pos hs) hb b1 h4 (by exact_mod_cast h4) hl
  have cmp := coeff_le hs hn sN
  have xl : 0 < log (n:ℝ) := by linarith
  constructor
  · apply d.1.trans
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right cmp (show 0≤(n:ℝ)^b by positivity)) (sq_nonneg (log (n:ℝ))))
    exact le_of_eq (by ring)
  apply d.2.trans
  apply le_trans (mul_le_mul_of_nonneg_right cmp xl.le)
  exact le_of_eq (by ring)

theorem paid_budget (hn : (10:ℝ)^20 ≤ log (n:ℝ))
    (he : 300 ≤ log (log n)) (hn6 : 6 < (n:ℝ))
    (hs : 0<s) (hs1 : s≤1) (sN : 1 ≤ s*log n) (sb : s≤b) (b1 : b≤1) :
    (paid n b s:ℝ) ≤ n * ((n:ℝ)^b * (log n)^16) := by
  obtain ⟨gc,sc,hl⟩ := grid_condition hn he hn6 hs hs1 sN sb b1
  obtain ⟨a,k⟩ := draw_size hn hn6 hs sN (hs.le.trans sb) b1 hl
  have l := (draw_size hn hn6 hs sN (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hl).1
  apply le_trans (Nat.cast_le.mpr (paid_le n b s))
  let x := log (n:ℝ)
  let U := (n:ℝ)^b
  have np : (0:ℝ)<n := by linarith
  have up : 1 ≤ U := one_le_rpow (by linarith) (hs.le.trans sb)
  have xp : 1 ≤ x := by unfold x;linarith
  have l2 : (draws n (1/2) (delta s) (xi b s):ℝ)^2 ≤ (n:ℝ)*x^12 := by
    apply le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) l 2)
    rw [mul_pow,←rpow_mul_natCast np.le,show (1:ℝ)/2*↑(2:ℕ)=1 by norm_num,rpow_one]
    unfold x
    exact le_of_eq (by ring)
  let w := (n:ℝ)*U*x^12
  have a1 : 2*(n:ℝ)*draws n b (delta s) (xi b s) ≤ 2*w := by
    have b := pow_le_pow_right₀ xp (by decide : 6 ≤ 12)
    have d := a.trans (mul_le_mul_of_nonneg_left b (by linarith : 0≤U))
    unfold w
    linarith only [mul_le_mul_of_nonneg_left d np.le]
  have a2 : (draws n (1/2) (delta s) (xi b s):ℝ)*draws n (1/2) (delta s) (xi b s) ≤ w := by
    rw [←sq]
    exact l2.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right np.le up) (by positivity))
  have a3 : 2*(n:ℝ)*DrawCounts.empiricalDraws n (delta s) (xi b s) ≤ 2*w := by
    have e := k.trans (pow_le_pow_right₀ xp (by decide : 5 ≤ 12))
    have b := e.trans (le_mul_of_one_le_left (by positivity) up)
    unfold w
    linarith only [mul_le_mul_of_nonneg_left b np.le]
  have wp : 0 ≤ w := by unfold w;positivity
  unfold queryCap
  push_cast
  calc
    _ ≤ 800*x * (4*x*(2*w+w) + 4*x*(2*w)) := by gcongr
    _ = (16000:ℝ)*n*U*x^14 := by unfold w;ring
    _ ≤ _ := by
      have v := pow_le_pow_right₀ xp (by decide : 1 ≤ 2)
      rw [pow_one] at v
      have ux : 16000 ≤ x^2 := by unfold x at *;linarith only [hn,v]
      have e := mul_le_mul_of_nonneg_right ux (by positivity : 0 ≤ (n:ℝ)*U*x^14)
      change _ ≤ (n:ℝ)*(U*x^16)
      linarith only [e]

#print axioms grid_condition
#print axioms draw_size
#print axioms paid_budget

end
end RoundBudget

