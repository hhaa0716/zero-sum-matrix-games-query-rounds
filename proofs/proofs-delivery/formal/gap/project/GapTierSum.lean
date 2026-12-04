import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

/-! Summing the weighted coordinate widths in the multiscale sampling bound. -/
namespace Paper01.GapTierSum
open Finset
noncomputable section

theorem shell_term {a y B : ℝ} (ha : 0<a) (hy : 0≤y) (hb : 0≤B) (i : ℕ) :
    B/(a*2^i)*Real.sqrt (a*2^(i+1)+y) ≤
      (B/a)*Real.sqrt (2*a+y)*(3/4:ℝ)^i := by
  have hi : 1≤(2:ℝ)^i := one_le_pow₀ (by norm_num)
  have hi' : (2:ℝ)^i ≤ ((3/2:ℝ)^2)^i := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hs : Real.sqrt (a*2^(i+1)+y) ≤ Real.sqrt (2*a+y)*(3/2:ℝ)^i := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · calc
        _ ≤ (2*a+y)*2^i := by rw [pow_succ]; nlinarith [mul_le_mul_of_nonneg_left hi hy]
        _ ≤ (2*a+y)*((3/2:ℝ)^2)^i := by gcongr
        _ = _ := by rw [mul_pow, Real.sq_sqrt (by positivity), ←pow_mul, ←pow_mul]; rw [Nat.mul_comm i 2]
  calc
    _ ≤ B/(a*2^i)*(Real.sqrt (2*a+y)*(3/2:ℝ)^i) := by gcongr
    _ = (B/a)*Real.sqrt (2*a+y)*(((3/2:ℝ)/2)^i) := by
      rw [div_pow (3/2:ℝ) 2 i]; simp only [div_eq_mul_inv, mul_inv_rev]; ring
    _ = _ := by norm_num

/-- Last truncation may be smaller than the next dyadic value. -/
theorem shell_sum {a y B : ℝ} (ha : 0<a) (hy : 0≤y) (hb : 0≤B)
    (H : ℕ) (t : ℕ → ℝ) (hupper : ∀ i < H, t i ≤ a*2^(i+1)) :
    ∑ i ∈ range H, B/(a*2^i)*Real.sqrt (t i+y) ≤
      4*(B/a)*Real.sqrt (2*a+y) := by
  have hgeom := geom_sum_mul (3/4:ℝ) H
  have hg : (∑ i ∈ range H, (3/4:ℝ)^i) ≤ 4 := by nlinarith [show 0≤(3/4:ℝ)^H by positivity]
  calc
    _ ≤ ∑ i ∈ range H, (B/a)*Real.sqrt (2*a+y)*(3/4:ℝ)^i := by
      apply sum_le_sum
      intro i hi
      calc
        _ ≤ B/(a*2^i)*Real.sqrt (a*2^(i+1)+y) := by gcongr; exact hupper i (mem_range.mp hi)
        _ ≤ _ := shell_term ha hy hb i
    _ = (B/a)*Real.sqrt (2*a+y)*(∑ i ∈ range H, (3/4:ℝ)^i) := (mul_sum ..).symm
    _ ≤ (B/a)*Real.sqrt (2*a+y)*4 := by gcongr
    _ = _ := by ring

theorem scale_constant {c y k : ℝ} (hc : 0<c) (hy : 0<y) :
    4*(k*Real.sqrt (c*y)/(c*y))*Real.sqrt (2*(c*y)+y) = 4*k*Real.sqrt (2+1/c) := by
  have ha : 0<c*y := by positivity
  have he : 2*(c*y)+y = (c*y)*(2+1/c) := by field_simp
  rw [he, Real.sqrt_mul ha.le]
  field_simp
  rw [Real.sq_sqrt ha.le]; ring

#print axioms shell_sum
#print axioms scale_constant
end
end Paper01.GapTierSum
