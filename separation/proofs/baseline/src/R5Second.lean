import R5Plant

namespace RoundBudget
open Matched Real Finset Paper01 Paper01.FirstReadNormalForm Paper01.Adaptive
open scoped Classical
noncomputable section
variable {n R : ℕ} {s p q : ℝ}

variable {Y : Type} [Fintype Y] {P : Law Y} {B e : ℝ}

/-- A bounded truncation is enough, with no martingale assumption on the truncation. -/
theorem second (W Z : Fin n → Y → ℝ)
    (unit : ∀ i, P.E (W i) = 1)
    (offdiag : ∀ i j, i≠j → P.E (fun y => W i y * W j y) ≤ 1)
    (nn : ∀ i y, 0 ≤ Z i y)
    (sub : ∀ i y, Z i y ≤ W i y)
    (cap : ∀ i y, Z i y ≤ B) :
    P.E (fun y => (∑ i, Z i y)^2) ≤ n*((n:ℝ)+B) := by
  have coord (i j : Fin n) :
      P.E (fun y => Z i y * Z j y) ≤ 1 + (if i=j then B else 0) := by
    by_cases h : i=j
    · subst j
      apply le_trans (b:=P.E (fun y => B * W i y))
      · exact P.mono fun y => mul_le_mul (cap i y) (sub i y) (nn i y) ((nn i y).trans (cap i y))
      rw [Law.smul,unit,if_pos rfl];linarith
    rw [if_neg h,add_zero]
    exact (P.mono fun y => mul_le_mul (sub i y) (sub j y) (nn j y) ((nn i y).trans (sub i y))).trans
      (offdiag i j h)
  have row (i : Fin n) :
      P.E (fun y => ∑ j, Z i y * Z j y) ≤ (n:ℝ)+B := by
    rw [Law.sumE _ (fun j y => Z i y * Z j y)]
    simpa [sum_add_distrib] using sum_le_sum (s:=univ) (fun j _ => coord i j)
  simp only [sq,sum_mul]
  simp only [mul_sum]
  rw [Law.sumE _ (fun i y => ∑ j, Z i y * Z j y)]
  simpa [mul_add] using sum_le_sum (s:=univ) (fun i _ => row i)

theorem test_point (x z w a : ℝ) (hx : 0<x) (hw : z≤w) (ha : 0≤a) (hu : a≤1) :
    w*a ≤ x*a+x/16+4/x*(z-x)^2+(w-z) := by
  have e := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hw)
  have h : (z-x)*a ≤ x/16+4/x*(z-x)^2 := by
    by_cases l : z≤x
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr l) ha) (by positivity)
    apply le_trans (mul_le_mul_of_nonneg_left hu (by linarith : 0≤z-x))
    rw [←sub_le_iff_le_add',div_mul_eq_mul_div,le_div_iff₀ hx]
    nlinarith only [sq_nonneg (2*(z-x)-x/4)]
  linarith

theorem test [NeZero n] (W Z : Fin n → Y → ℝ)
    (unit : ∀ i, P.E (W i) = 1)
    (offdiag : ∀ i j, i≠j → P.E (fun y => W i y * W j y) ≤ 1)
    (nn : ∀ i y, 0 ≤ Z i y)
    (sub : ∀ i y, Z i y ≤ W i y)
    (cap : ∀ i y, Z i y ≤ B)
    (loss : (∑ i, P.E (fun y => W i y-Z i y)) ≤ e)
    (f : Y → ℝ) (fnn : ∀ y, 0 ≤ f y) (fu : ∀ y, f y ≤ 1) :
    (∑ i, P.E (fun y => W i y * f y)) ≤ n*P.E f + n/16 + 4*B + 9*e := by
  let z := fun y => ∑ i, Z i y
  let w := fun y => ∑ i, W i y
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have ew : P.E w = n := by simp [w,Law.sumE _ W,unit]
  have loss' : P.E w - P.E z ≤ e := by
    rw [Law.sub]
    unfold w z
    simp only [←sum_sub_distrib]
    rw [Law.sumE _ (fun i y => W i y - Z i y)]
    exact loss
  have s2 : P.E (fun y => (z y-n)^2) ≤ (n:ℝ)*B+2*n*e := by
    have s0 : P.E (fun y => z y^2) ≤ n*((n:ℝ)+B) := second W Z unit offdiag nn sub cap
    have id (y) : (z y-n)^2 = z y^2 - 2*n*z y + n^2 := by ring
    simp only [id]
    rw [Law.add,←Law.sub,Law.smul,Law.const]
    rw [ew] at loss'
    linarith only [s0,mul_le_mul_of_nonneg_left loss' hn.le]
  have tt := P.mono fun y => test_point n (z y) (w y) (f y) hn
    (sum_le_sum (fun i _ => sub i y)) (fnn y) (fu y)
  rw [Law.add,Law.add,Law.add,Law.smul,Law.const,Law.smul,←Law.sub] at tt
  have r : 4/(n:ℝ)*P.E (fun y => (z y-n)^2) ≤ 4*B+8*e := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hn]
    linarith
  rw [←Law.sumE _ (fun i y => W i y * f y)]
  simp only [←sum_mul]
  linarith only [tt,r,loss']

#print axioms second
#print axioms test
end
end RoundBudget

