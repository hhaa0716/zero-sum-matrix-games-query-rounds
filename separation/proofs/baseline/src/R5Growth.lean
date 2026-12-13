import R5Cross
import R5Log

namespace RoundBudget
open Matched Real Finset Paper01 Paper01.FirstReadNormalForm Paper01.Adaptive
open scoped Classical
noncomputable section
variable {n R : ℕ} {s p q : ℝ}

variable {d : ℝ}
theorem rise (hp : 0 < p) (_hd : 100 ≤ d) (scale : p⁻¹ ≤ d) (u : ℕ) :
    p⁻¹ ^ u ≤ exp (((u:ℝ)+d)^2) := by
  have k : log (p⁻¹) ≤ d := (log_le_sub_one_of_pos (inv_pos.mpr hp)).trans (by linarith)
  rw [←log_le_iff_le_exp (by positivity),log_pow]
  nlinarith only [mul_le_mul_of_nonneg_left k (Nat.cast_nonneg u),sq_nonneg (u:ℝ),
    sq_nonneg d,mul_nonneg (Nat.cast_nonneg (α:=ℝ) u) (by linarith : 0≤d)]

theorem step_growth (hp : 0 < p) (hd : 100 ≤ d) (scale : p⁻¹ ≤ d) (t : ℕ) :
    star ((limit p d (t+1):ℝ)+d) ≤ star ((limit p d t:ℝ)+d)+7 := by
  let u := limit p d t
  let x := (u:ℝ)+d
  have hx : 100 ≤ x := by unfold x;linarith [Nat.cast_nonneg (α:=ℝ) u]
  have h1 : 1 ≤ x := by linarith
  have h2 : 1 ≤ x^2 := one_le_pow₀ h1
  have h3 : 1 ≤ exp (x^2) := one_le_exp_iff.mpr (sq_nonneg x)
  have b : (limit p d (t+1):ℝ)+d ≤ (3*x)*exp (x^2) := by
    rw [limit,Nat.cast_add]
    change (u:ℝ)+⌈d*p⁻¹^u⌉₊ + d ≤ _
    have hd' : 0≤d := by linarith
    have ce := Nat.ceil_lt_add_one (show 0≤d*p⁻¹^u by positivity)
    have e : d*p⁻¹^u ≤ x*exp (x^2) :=
      mul_le_mul (by unfold x;linarith [Nat.cast_nonneg (α:=ℝ) u]) (rise hp hd scale u)
        (by positivity) (by linarith)
    have h := mul_le_mul_of_nonneg_left h3 (show 0≤x by linarith)
    linarith only [ce,e,h,h1,show (u:ℝ)+d=x from rfl]
  have star3 : star 3 ≤ star x := star_mono (by linarith)
  have a := star_product (show 1 ≤ (3:ℝ) by norm_num) h1
  have c := star_product (show 1 ≤ 3*x by linarith) h3
  rw [star_exp h2] at c
  have e := star_sq h1
  change _ ≤ star x+7
  have z := star_mono b
  omega

theorem growth (hp : 0 < p) (hd : 100 ≤ d) (scale : p⁻¹ ≤ d) (t : ℕ) :
    star ((limit p d t:ℝ)+d) ≤ star d + 7*t := by
  induction t with
  | zero => simp [limit]
  | succ t ih =>
    have a := step_growth hp hd scale t
    omega

theorem end_growth (hp : 0 < p) (hd : 100 ≤ d) (scale : p⁻¹ ≤ d)
    (t : ℕ) (h : (n:ℝ) ≤ 100*p⁻¹ ^ limit p d t) :
    star n ≤ star d + 7*t + 5 := by
  let u := limit p d t
  let x := (u:ℝ)+d
  have hx : 100 ≤ x := by unfold x;linarith [Nat.cast_nonneg (α:=ℝ) u]
  have h1 : 1 ≤ x := by linarith
  have h2 : 1 ≤ x^2 := one_le_pow₀ h1
  have h3 : 1 ≤ exp (x^2) := one_le_exp_iff.mpr (sq_nonneg x)
  have a : star n ≤ star (100*exp (x^2)) := star_mono
    (h.trans (mul_le_mul_of_nonneg_left (rise hp hd scale u) (by norm_num)))
  have b := star_mono hx
  have c := star_product (show 1 ≤ (100:ℝ) by norm_num) h3
  rw [star_exp h2] at c
  have e := star_sq h1
  have z : star x ≤ star d + 7*t := growth hp hd scale t
  omega

#print axioms growth
#print axioms end_growth
end
end RoundBudget

