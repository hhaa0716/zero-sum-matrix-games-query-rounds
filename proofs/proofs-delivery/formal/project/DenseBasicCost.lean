import DrawCounts
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Section 4's one-time row sample. A single explicit constant works with
the more conservative shared empirical-net size used by the Lean samplers. -/
namespace Paper01.Upper.DenseBasicCost
open Paper01.DrawCounts
noncomputable section

def preRows (n : ℕ) (δ ξ : ℝ) : ℕ :=
  ⌈32 * Real.sqrt n * (δ⁻¹ * Real.log (2*(n:ℝ)) + Real.sqrt (Real.log (2/ξ)))⌉₊

theorem preRows_pos {n : ℕ} (hn : 0 < n) {δ ξ : ℝ} (hd : 0 < δ) : 0 < preRows n δ ξ := by
  unfold preRows
  apply Nat.ceil_pos.mpr
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have : 0 < Real.log (2*(n:ℝ)) := Real.log_pos (by linarith)
  have : 0 < (n : ℝ) := by linarith
  positivity

/-- Setting eta = K/n makes the K initial row draws sufficient to cap the
number of simultaneously violating rows by K, even for posterior choices
of the strategy. This is the exact entropy bound consumed by the row lemma. -/
theorem preRows_entropy {n : ℕ} (hn : 0 < n) {δ ξ : ℝ}
    (hd : 0 < δ) (hd1 : δ ≤ 1) (hξ : 0 < ξ) :
    (netSize n δ : ℝ) * Real.log n - Real.log ξ ≤
      (preRows n δ ξ : ℝ) * ((preRows n δ ξ : ℝ) / n) := by
  let L := Real.log (2*(n:ℝ))
  let R := Real.sqrt (Real.log (2/ξ))
  let Z := δ⁻¹ * L
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hnp : 0 < (n:ℝ) := by linarith
  have hlog : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith)
  have Lhalf : 1 ≤ 2 * L := by linarith [Real.log_two_gt_d9]
  have Lpos : 0 ≤ L := by linarith
  have Rpos : 0 ≤ R := Real.sqrt_nonneg _
  have Zpos : 0 ≤ Z := mul_nonneg (inv_nonneg.mpr hd.le) Lpos
  have h4 : Real.log (4*(n:ℝ)) ≤ 2*L := by
    rw [show 4*(n:ℝ) = 2*(2*(n:ℝ)) by ring, Real.log_mul (by norm_num) (by positivity)]
    change Real.log 2 + L ≤ _
    linarith
  have logn : Real.log (n:ℝ) ≤ L := Real.log_le_log hnp (by linarith)
  have scale : 1 ≤ δ⁻¹ := (one_le_inv₀ hd).mpr hd1
  have scale2 : 1 ≤ (δ⁻¹)^2 := one_le_pow₀ scale
  have clip : 1 ≤ 2*((δ⁻¹)^2*L) :=
    Lhalf.trans (by nlinarith [mul_le_mul_of_nonneg_right scale2 Lpos])
  have hraw : 0 ≤ 128*(δ⁻¹)^2*Real.log (4*(n:ℝ)) := by
    have := Real.log_nonneg (by linarith : 1 ≤ 4*(n:ℝ)); positivity
  have slab : (netSize n δ : ℝ) ≤ 258 * ((δ⁻¹)^2*L) := by
    have ceiling := (Nat.ceil_lt_add_one hraw).le
    have jump := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 128*(δ⁻¹)^2)
    unfold netSize
    linarith
  have net : (netSize n δ : ℝ) * Real.log n ≤ 258*Z^2 := by
    calc
      _ ≤ (netSize n δ : ℝ)*L := mul_le_mul_of_nonneg_left logn (by positivity)
      _ ≤ (258*((δ⁻¹)^2*L))*L := mul_le_mul_of_nonneg_right slab Lpos
      _ = _ := by dsimp [Z]; ring
  have residual : -Real.log ξ ≤ R^2 := by
    have sq : Real.log (2/ξ) ≤ (Real.sqrt (Real.log (2/ξ)))^2 := by
      by_cases h : 0 ≤ Real.log (2/ξ)
      · exact (Real.sq_sqrt h).symm.le
      · exact (le_of_not_ge h).trans (sq_nonneg _)
    have log2 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    refine le_trans ?_ sq
    rw [Real.log_div (by norm_num) hξ.ne']
    linarith only [log2]
  have ideal : (netSize n δ : ℝ) * Real.log n - Real.log ξ ≤ 1024*(Z+R)^2 := by
    nlinarith only [net,residual,sq_nonneg Z,sq_nonneg R,mul_nonneg Zpos Rpos]
  have target : 32*Real.sqrt n*(Z+R) ≤ (preRows n δ ξ : ℝ) := Nat.le_ceil _
  have target0 : 0 ≤ 32*Real.sqrt n*(Z+R) := by positivity
  have squared := mul_self_le_mul_self target0 target
  have rearr : (32*Real.sqrt n*(Z+R)) * (32*Real.sqrt n*(Z+R)) =
      1024*(Z+R)^2*n := by
    calc
      _ = 1024*(Z+R)^2*(Real.sqrt n)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hnp.le]
  rw [rearr] at squared
  calc
    _ ≤ 1024*(Z+R)^2 := ideal
    _ ≤ (preRows n δ ξ : ℝ)*(preRows n δ ξ : ℝ)/(n:ℝ) := (le_div_iff₀ hnp).mpr squared
    _ = _ := by ring

/-- At every positive dimension, the pre-read count is O_{δ,ξ}(sqrt(n) log(2n)).
This upper bound uses the exact same K as the entropy lemma. -/
theorem preRows_le {n : ℕ} (hn : 0 < n) {δ ξ : ℝ} (hd : 0 < δ) :
    (preRows n δ ξ : ℝ) ≤
      (32*(δ⁻¹+2*Real.sqrt (Real.log (2/ξ)))+2)*(Real.sqrt n * Real.log (2*(n:ℝ))) := by
  let L := Real.log (2*(n:ℝ))
  let R := Real.sqrt (Real.log (2/ξ))
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hr : 1 ≤ Real.sqrt n := by simpa using Real.sqrt_le_sqrt hn1
  have hlog : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith)
  have hl : 1 ≤ 2*L := by linarith [Real.log_two_gt_d9]
  have hl0 : 0 ≤ L := by linarith
  have hprod : 1 ≤ 2*(Real.sqrt n * L) := by nlinarith [mul_le_mul_of_nonneg_right hr hl0]
  have hs : R ≤ (2*R)*L := by nlinarith [mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg _ : 0 ≤ R)]
  have hh : δ⁻¹*L+R ≤ (δ⁻¹+2*R)*L := by linarith
  have scaled := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 32*Real.sqrt n)
  have hv : 0 ≤ 32*Real.sqrt n*(δ⁻¹*L+R) := by dsimp [R]; positivity
  have hc := (Nat.ceil_lt_add_one hv).le
  change (⌈32*Real.sqrt n*(δ⁻¹*L+R)⌉₊:ℝ) ≤ (32*(δ⁻¹+2*R)+2)*(Real.sqrt n*L)
  linarith

#print axioms preRows_entropy
#print axioms preRows_le
end
end Paper01.Upper.DenseBasicCost
