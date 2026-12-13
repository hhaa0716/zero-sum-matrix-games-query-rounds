import BaseT

/-! Apply the complex-circle estimate to the entire proxy, using a single
Taylor polynomial for every real row parameter in the half-radius interval. -/

namespace Unified.ComplexBound
open Real Finset
noncomputable section

variable {κ : Type*} (S : Finset κ) (c : κ → ℝ)

theorem cut_tail {r H h m : ℝ} (hr : 0 < r) (hr' : r ≤ 1/3)
    (hc : ∀ j ∈ S, |c j| ≤ 1) (hH : 0 < H) (hh0 : 0 ≤ h)
    (hh : h ≤ H) (hm : 0 ≤ m) (hmr : m*r^2 ≤ H) (L : ℕ) :
    ∃ u : ℕ → ℝ, ∀ b : ℝ, |b| ≤ r/2 →
      |endpoint S c b * (1-(h+m*b^2)/H)^4 - ∑ k ∈ range (L+1), u k * b^k| ≤
        (1/2:ℝ)^L * ((endpoint S c r + endpoint S c (-r)) *
          Real.exp (2*r^2*∑ j ∈ S, (c j)^2)) * 16 := by
  let g := fun z : ℂ => ((↑(1-h/H) : ℂ) - (↑(m/H) : ℂ)*z^2)^4
  let f := fun z : ℂ => F S c z * g z
  have difF : Differentiable ℂ (F S c) :=
    Differentiable.fun_finsetProd (f := fun i z => 1 + z * (c i : ℂ))
      (fun _ _ => differentiable_const _ |>.add
        (differentiable_id.mul (differentiable_const _)))
  have dif : Differentiable ℂ f := by
    apply difF.mul
    dsimp only [g]
    fun_prop
  have major (z : ℂ) (hz : ‖z‖ = r) :
      ‖f z‖ ≤ ((endpoint S c r + endpoint S c (-r)) *
          Real.exp (2*r^2*∑ j ∈ S, (c j)^2)) * 16 := by
    dsimp only [f]
    rw [norm_mul]
    refine mul_le_mul (circle S c hr' hc hz) ?_ (norm_nonneg _)
      ((norm_nonneg _).trans (circle S c hr' hc hz))
    dsimp only [g]
    rw [norm_pow]
    have major : ‖(↑(1-h/H) : ℂ) - (↑(m/H) : ℂ)*z^2‖ ≤ 2 := by
      apply (norm_sub_le _ _).trans
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
        (sub_nonneg.mpr ((div_le_one hH).mpr hh)), norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (div_nonneg hm hH.le), norm_pow, hz,
        div_mul_eq_mul_div]
      linarith [(div_le_one hH).mpr hmr,div_nonneg hh0 hH.le]
    exact (pow_le_pow_left₀ (norm_nonneg _) major 4).trans (by norm_num)
  have axis (b : ℝ) : f b = Complex.ofReal (endpoint S c b * (1-(h+m*b^2)/H)^4) := by
    dsimp only [f,g]
    rw [real_axis]
    have eq : (1-h/H) - m/H*b^2 = 1-(h+m*b^2)/H := by ring
    simp only [← eq, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub]
  refine ⟨fun k => (coeff f k).re, ?_⟩
  intro b hb
  have hn : ‖(b:ℂ)‖ ≤ r/2 := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hb
  have e := (Complex.abs_re_le_norm _).trans (half_tail dif hr major hn L)
  rw [mul_assoc]
  simpa only [axis, Complex.sub_re, Complex.ofReal_re, Complex.re_sum,
    ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero] using e

#print axioms cut_tail
end
end Unified.ComplexBound
