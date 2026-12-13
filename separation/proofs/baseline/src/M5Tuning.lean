import M5Asymptotic
import Q5Tax
import R5Log

namespace Review.Fine
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch Engine RoundBudget Filter
open scoped Classical
noncomputable section
variable {n J m K N T k : ℕ} {s e q g B H ρ α : ℝ}

def W (n T : ℕ) := T*log (2*n:ℝ)
def height (n T : ℕ) := (⌈log (W n T)⌉₊:ℝ)
def slots (n : ℕ) := ⌊(n:ℝ)/log n⌋₊
def bill (n T : ℕ) (B g : ℝ) := B^2*n*T^2*g
def steps (n T : ℕ) (g : ℝ) := RoundBudget.star (W n T)+5-RoundBudget.star g

structure Data (n T : ℕ) (B H g : ℝ) : Prop where
  bn : 16 ≤ B
  lg : B ≤ log n
  np : 2 ≤ n
  tp : 0 < T
  tu : (T:ℝ) ≤ 65*(n:ℝ)^((1:ℝ)/2)
  gh : 1 ≤ g
  gu : g ≤ height n T
  big : B ≤ H
  small : B*H*log n ≤ n

variable (p : Data n T B H g)
namespace Data
include p
theorem bp : 0<B := by linarith [p.bn]
theorem gp : 0<g := by linarith [p.gh]
theorem hp : 1≤H := by linarith [p.bn,p.big]
theorem lp : 10≤log n := by linarith [p.lg,p.bn]
theorem nr : 1≤(n:ℝ) := by exact_mod_cast (show 1 ≤ n from by have := p.np;omega)
theorem br : B ≤ n := p.lg.trans (by linarith [log_le_sub_one_of_pos (show 0 < (n:ℝ) by linarith [p.nr])])
theorem tr : 1≤(T:ℝ) := by exact_mod_cast p.tp
theorem wlow : T*log n ≤ W n T := by
  have np : 0 < (n:ℝ) := by linarith [p.nr]
  unfold W
  rw [log_mul (by norm_num) np.ne']
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (log_nonneg (by norm_num)))
    (Nat.cast_nonneg _)
theorem wl : B ≤ W n T :=
  p.lg.trans ((le_mul_of_one_le_left (by linarith [p.lp]) p.tr).trans p.wlow)
theorem logw : 0 ≤ log (W n T) := log_nonneg (by linarith [p.wl,p.bn])

theorem hcap : height n T ≤ 4*log n ∧ height n T ≤ W n T := by
  have np : 0 < (n:ℝ) := by linarith [p.nr]
  have wp : 0 < W n T := p.bp.trans_le p.wl
  have r : (T:ℝ) ≤ 65*n := p.tu.trans (mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_le p.nr (by norm_num : (1:ℝ)/2≤1)).trans_eq (rpow_one _))
    (by norm_num))
  have l : W n T ≤ 130*(n:ℝ)^2 := by
    unfold W
    apply (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity)) (Nat.cast_nonneg T)).trans
    nlinarith [mul_le_mul_of_nonneg_right r np.le]
  have top := log_le_log wp l
  rw [log_mul (by norm_num) (by positivity),log_pow] at top
  have small : log 130 ≤ 8 := by
    rw [log_le_iff_le_exp (by norm_num),show (8:ℝ) = (8:ℕ)*1 by norm_num,exp_nat_mul]
    exact (by norm_num : (130:ℝ) ≤ 2^8).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _)
  have lh : height n T < log (W n T)+1 := Nat.ceil_lt_add_one p.logw
  push_cast at top
  exact ⟨by linarith [p.lp],by linarith [log_le_sub_one_of_pos wp]⟩

theorem charge : Engine.stageCost n T (size n T) (slots n) ≤ 8000*n*T := by
  have l : 0 < log n := by linarith [p.lp]
  have c : (slots n:ℝ)*log n ≤ n := (le_div_iff₀ l).mp (Nat.floor_le (by positivity))
  have m := (stage_length p.lp p.tp).2.2
  have u : log n ≤ n := by linarith [log_le_sub_one_of_pos (show 0 < (n:ℝ) by linarith [p.nr])]
  unfold stageCost
  linarith only [mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ (slots n:ℝ)+1),
    mul_le_mul_of_nonneg_right c (Nat.cast_nonneg (α:=ℝ) T),
    mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α:=ℝ) T),
    show 0≤(n:ℝ)*T by positivity]

def tune (p : Data n T B H g) : Tuning T where
  c := 1 / bill n T B g
  P := 4*log n/n
  L := B*height n T
  b := B*g
  d := 8/B
  m := ⌈B*T⌉₊
  cp := by have := p.tp;have := p.bp;have := p.gp;have : 0<n := by have := p.np;omega
           unfold bill;positivity
  pp := by have : 0<n := by have := p.np;omega
           have : 0 < log n := by linarith [p.lp]
           positivity
  bp := one_le_mul_of_one_le_of_one_le (by linarith [p.bn]) p.gh
  cap := mul_le_mul_of_nonneg_left p.gu p.bp.le
  dp := div_pos (by norm_num) p.bp
  du := (div_le_one p.bp).mpr (by linarith [p.bn])
  rare := by
    have z : B ≤ exp (2*(B*g)) := by
      linarith [Real.add_one_le_exp (2*(B*g)),le_mul_of_one_le_right p.bp.le p.gh,p.bp]
    rw [shrink,neg_mul,exp_neg,←div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) p.bp z
  mp := Nat.ceil_pos.mpr (mul_pos p.bp (Nat.cast_pos.mpr p.tp))

theorem count : RoundBudget.star p.tune.L+1 < RoundBudget.star p.tune.b+steps n T g := by
  have a : 1 ≤ W n T := by linarith [p.wl,p.bn]
  have l := (star_mono (mul_le_mul p.wl p.hcap.2 (p.gp.le.trans p.gu) (by linarith : 0≤W n T))).trans
    (by simpa [sq] using star_sq a)
  have f : RoundBudget.star g ≤ RoundBudget.star (B*g) := star_mono (le_mul_of_one_le_left p.gp.le (by linarith [p.bn]))
  simp only [tune,steps]
  omega

#print axioms count
#print axioms charge
end Data
end
end Review.Fine
