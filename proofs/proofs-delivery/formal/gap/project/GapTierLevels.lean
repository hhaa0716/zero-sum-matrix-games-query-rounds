import GapTierCost
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The logarithmic number of dyadic tiers and the exact cap at the last tier. -/
namespace Paper01.GapTierCost
open Filter
noncomputable section

def lastIndex (a z : ℝ) : ℕ := ⌈Real.log (z/a) / Real.log 2⌉₊
def tier (a z : ℝ) (i : ℕ) := min (a*(2:ℝ)^i) z

theorem final_tier {a z : ℝ} (ha : 0<a) (hz : 0<z) :
    tier a z (lastIndex a z) = z := by
  have htwo : 0<Real.log 2 := Real.log_pos (by norm_num)
  have h := Nat.le_ceil (Real.log (z/a) / Real.log 2)
  change _ ≤ ((lastIndex a z):ℝ) at h
  have hl : Real.log (z/a) ≤ Real.log 2 * (lastIndex a z : ℝ) := by
    simpa [mul_comm] using (div_le_iff₀ htwo).mp h
  have hex := Real.exp_le_exp.mpr hl
  rw [Real.exp_log (div_pos hz ha), ←Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), Real.rpow_natCast] at hex
  exact min_eq_right (by simpa [mul_comm] using (div_le_iff₀ ha).mp hex)

theorem lower_tiers {a z : ℝ} {i : ℕ} (ha : 0<a) (hz : 0<z)
    (hi : i < lastIndex a z) : tier a z i = a*2^i := by
  have ht : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hl : (i:ℝ) < Real.log (z/a)/Real.log 2 := Nat.lt_ceil.mp hi
  have h := Real.exp_lt_exp.mpr ((lt_div_iff₀ ht).mp hl)
  rw [mul_comm (i:ℝ), ←Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), Real.rpow_natCast,
      Real.exp_log (div_pos hz ha)] at h
  exact min_eq_left (by simpa [mul_comm] using (lt_div_iff₀ ha).mp h |>.le)

theorem layer_count {n : ℕ} {a : ℝ} (ha : 1≤a) (hy : 1≤y n) (hx : 0<x n) :
    lastIndex a (x n/10) + 1 ≤ layers 4 n := by
  have haz : 0<a := by linarith
  have hdiv : x n / 10 / a ≤ x n := by
    calc
      _ ≤ x n/10 := div_le_self (by positivity) ha
      _ ≤ x n := by linarith
  have hlog := Real.log_le_log (by positivity : 0<x n/10/a) hdiv
  have htwo : (1:ℝ)/2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl : Real.log (x n/10/a) / Real.log 2 ≤ 2*y n := by
    apply (div_le_iff₀ (by linarith : 0<Real.log 2)).mpr
    apply hlog.trans
    change y n ≤ _
    nlinarith [mul_nonneg (show 0≤y n by linarith) (show 0≤Real.log 2-1/2 by linarith)]
  have h1 : lastIndex a (x n/10) ≤ ⌈2*y n⌉₊ := Nat.ceil_mono hl
  have h2 := Nat.ceil_lt_add_one (by linarith : 0≤2*y n)
  have h4 := Nat.le_ceil (4*y n)
  have hh : ((⌈2*y n⌉₊:ℕ):ℝ)+1 ≤ (⌈4*y n⌉₊:ℝ) := by linarith
  exact (Nat.add_le_add_right h1 1).trans (by exact_mod_cast hh)

theorem draws_mono {n : ℕ} {K a b : ℝ} (hk : 0≤K) (hy : 0≤y n) (h : a≤b) :
    draws K a n ≤ draws K b n := by
  apply Nat.ceil_mono
  gcongr

/-- Each actual tier is at most the declared largest pool size. -/
theorem each_pool {n : ℕ} {K a : ℝ} (hk : 0≤K) (hy : 0≤y n) (i : ℕ) :
    draws K (tier a (x n/10) i) n ≤ large K n :=
  draws_mono hk hy (min_le_right _ _)

#print axioms final_tier
#print axioms lower_tiers
#print axioms layer_count
#print axioms each_pool
end
end Paper01.GapTierCost
