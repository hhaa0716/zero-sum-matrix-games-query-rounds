import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Section 6. The signed real coefficients are c j = Xᵢⱼ aⱼ.
No assertion about the law of those coefficients is needed here. -/
namespace Unified.ComplexBound
open Finset Real
noncomputable section

private theorem one_complex (v : ℂ) :
    ‖1 + v‖ ≤ Real.exp (v.re + ‖v‖^2 / 2) := by
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  rw [sq (Real.exp _), ← Real.exp_add]
  apply le_trans _ (Real.add_one_le_exp _)
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im]
  linarith

private theorem one_real (x : ℝ) (h : -(1/3:ℝ) ≤ x) :
    Real.exp (x - (3/2)*x^2) ≤ 1+x := by
  let y := x - (3/2)*x^2
  have e := Real.add_one_le_exp (-y)
  have sq : 0 ≤ x^2*(1+3*x) := mul_nonneg (sq_nonneg _) (by linarith)
  have hh : 1 ≤ (1+x)*Real.exp (-y) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left e (show 0 ≤ 1+x by linarith))
    dsimp only [y]
    linarith
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), one_mul] at hh
  exact hh

variable {ι : Type*} (S : Finset ι) (c : ι → ℝ)

def F (z : ℂ) : ℂ := ∏ j ∈ S, (1 + z * (c j : ℂ))
def endpoint (x : ℝ) : ℝ := ∏ j ∈ S, (1 + x * c j)

private theorem lower (x : ℝ) (h : ∀ j ∈ S, -(1/3:ℝ) ≤ x * c j) :
    Real.exp (x * ∑ j ∈ S, c j - (3/2)*x^2*(∑ j ∈ S, (c j)^2)) ≤ endpoint S c x := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Real.exp_sum]
  apply Finset.prod_le_prod (fun i _ => (Real.exp_pos _).le)
  intro i hi
  simpa only [mul_pow, mul_assoc] using one_real (x*c i) (h i hi)

/-- Complex likelihood at every point of the circle is controlled by the two
real likelihoods. The radius condition here permits up to 1/3. -/
theorem circle {r : ℝ} (hr : r ≤ 1/3) (hc : ∀ j ∈ S, |c j| ≤ 1)
    {z : ℂ} (hz : ‖z‖ = r) :
    ‖F S c z‖ ≤ (endpoint S c r + endpoint S c (-r)) *
      Real.exp (2*r^2*∑ j ∈ S, (c j)^2) := by
  let a := ∑ j ∈ S, (c j)^2
  let b := ∑ j ∈ S, c j
  have pos : 0 ≤ r := hz ▸ norm_nonneg z
  have upper : ‖F S c z‖ ≤ Real.exp (z.re*b + (r^2/2)*a) := by
    dsimp only [F,a,b]
    rw [norm_prod, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Real.exp_sum]
    apply Finset.prod_le_prod (fun i _ => norm_nonneg _)
    intro i _
    apply (one_complex (z*(c i : ℂ))).trans
    apply Real.exp_le_exp.mpr
    rw [norm_mul, hz, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    linarith
  have bounds (i : ι) (hi : i ∈ S) : |r*c i| ≤ 1/3 := by
    rw [abs_mul, abs_of_nonneg pos]
    exact (mul_le_of_le_one_right pos (hc i hi)).trans hr
  have ep := lower S c r (fun i hi => (abs_le.mp (bounds i hi)).1)
  have em := lower S c (-r) (fun i hi => by
    rw [neg_mul]
    linarith [(abs_le.mp (bounds i hi)).2])
  rw [neg_sq] at em
  have re : |z.re| ≤ r := hz ▸ Complex.abs_re_le_norm z
  have cmp : Real.exp (z.re*b-(3/2)*r^2*a) ≤ endpoint S c r + endpoint S c (-r) := by
    rcases le_total 0 b with h|h
    · apply le_trans _ (le_add_of_le_of_nonneg ep ((Real.exp_pos _).le.trans em))
      exact Real.exp_le_exp.mpr (sub_le_sub (mul_le_mul_of_nonneg_right (abs_le.mp re).2 h) le_rfl)
    · apply le_trans _ (le_add_of_nonneg_of_le ((Real.exp_pos _).le.trans ep) em)
      exact Real.exp_le_exp.mpr (sub_le_sub (mul_le_mul_of_nonpos_right (abs_le.mp re).1 h) le_rfl)
  apply upper.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right cmp (Real.exp_pos _).le)
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  change z.re*b + r^2/2*a ≤ z.re*b - (3/2)*r^2*a + 2*r^2*a
  linarith

#print axioms circle

/-- The coefficient sequence depends on the transcript and not on b. -/
def coeff (f : ℂ → ℂ) (k : ℕ) : ℂ :=
  (k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0

theorem half_tail {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {r C : ℝ} (hr : 0 < r) (hc : ∀ z : ℂ, ‖z‖ = r → ‖f z‖ ≤ C)
    {b : ℂ} (hb : ‖b‖ ≤ r/2) (L : ℕ) :
    ‖f b - ∑ k ∈ range (L+1), coeff f k * b^k‖ ≤ (1/2:ℝ)^L * C := by
  have hC : 0 ≤ C := (norm_nonneg _).trans
    (hc (r : ℂ) (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]))
  have term (k : ℕ) : ‖coeff f k * b^k‖ ≤ (1/2:ℝ)^k * C := by
    have est := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
      (c := 0) (C := C) k hr hf.diffContOnCl
      (fun z h => hc z (by simpa [Metric.mem_sphere] using h))
    have hfact : 0 < (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
    rw [coeff, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
    calc
      _ ≤ (k.factorial:ℝ)⁻¹ * ((k.factorial:ℝ)*C/r^k) * ‖b‖^k :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left est (by positivity)) (by positivity)
      _ = (‖b‖/r)^k * C := by rw [div_pow]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hr).mpr (by linarith)) k) hC
  have ht : HasSum (fun k => coeff f k * b^k) (f b) := by
    simpa only [coeff, sub_zero, smul_eq_mul, ← mul_assoc,
      mul_right_comm _ (iteratedDeriv _ _ _) _] using Complex.hasSum_taylorSeries_of_entire hf 0 b
  have gs := ((hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num)
    (by norm_num)).mul_right ((1/2:ℝ)^(L+1))).mul_right C
  have ans := ((hasSum_nat_add_iff' (L+1)).mpr ht).norm_le_of_bounded gs
    (fun i => by simpa only [pow_add] using term (i + (L+1)))
  convert ans using 1
  rw [pow_succ]
  ring

theorem circle_tail {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/3)
    (hc : ∀ j ∈ S, |c j| ≤ 1) {b : ℂ} (hb : ‖b‖ ≤ r/2) (L : ℕ) :
    ‖F S c b - ∑ k ∈ range (L+1), coeff (F S c) k * b^k‖ ≤
      (1/2:ℝ)^L * ((endpoint S c r + endpoint S c (-r)) *
        Real.exp (2*r^2*∑ j ∈ S, (c j)^2)) := by
  refine half_tail ?_ hr (fun _ hz => circle S c hr' hc hz) hb L
  exact Differentiable.fun_finsetProd (f := fun i z => 1 + z * (c i : ℂ))
    (fun _ _ => differentiable_const _ |>.add
      (differentiable_id.mul (differentiable_const _)))

#print axioms half_tail
#print axioms circle_tail

theorem real_axis (x : ℝ) : F S c x = (endpoint S c x : ℂ) := by
  simp [F, endpoint, Complex.ofReal_prod]

/-- The same real polynomial works on the entire half-radius interval.
An energy bound A may include columns outside this product. -/
theorem real_tail {r A : ℝ} (hr : 0 < r) (hr' : r ≤ 1/3)
    (hc : ∀ j ∈ S, |c j| ≤ 1) (hA : (∑ j ∈ S, (c j)^2) ≤ A) (L : ℕ) :
    ∃ u : ℕ → ℝ, ∀ b : ℝ, |b| ≤ r/2 →
      |endpoint S c b - ∑ k ∈ range (L+1), u k * b^k| ≤
        (1/2:ℝ)^L * ((endpoint S c r + endpoint S c (-r)) * Real.exp (2*r^2*A)) := by
  refine ⟨fun k => (coeff (F S c) k).re, ?_⟩
  intro b hb
  have hn : ‖(b:ℂ)‖ ≤ r/2 := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hb
  have e := (Complex.abs_re_le_norm _).trans (circle_tail S c hr hr' hc hn L)
  have pe (x : ℝ) (hx : |x| = r) : 0 ≤ endpoint S c x := by
    apply Finset.prod_nonneg
    intro j hj
    have bound : |x*c j| ≤ 1/3 := by
      rw [abs_mul, hx]
      exact (mul_le_of_le_one_right hr.le (hc j hj)).trans hr'
    linarith [(abs_le.mp bound).1]
  have pp := add_nonneg (pe r (abs_of_pos hr)) (pe (-r) (by rw [abs_neg, abs_of_pos hr]))
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hA (show 0 ≤ 2*r^2 by positivity))) pp)
      (show 0 ≤ (1/2:ℝ)^L by positivity))
  simpa only [real_axis, Complex.sub_re, Complex.ofReal_re, Complex.re_sum,
    ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero] using e

#print axioms real_tail
end
end Unified.ComplexBound

