import BaseT
import CutScalar
import CutPoly

/-! Polynomial cutoff for a one-row replacement at a leaf. The entire proxy
coincides with the clipped polynomial for h + m x² ≤ H. Beyond the
threshold we charge the discrepancy to the actual leaf mass. -/

namespace Matched.Center
open Finset Real Unified.ComplexBound Unified.Mixture
noncomputable section

variable {ι : Type} [Fintype ι] {κ : Type*}

theorem cut_endpoint_nonneg (S : Finset κ) (c : κ → ℝ) {r t : ℝ}
    (hr' : r ≤ 1/3) (hc : ∀ j ∈ S, |c j| ≤ 1) (ht : |t| ≤ r) :
    0 ≤ endpoint S c t := by
  apply Finset.prod_nonneg
  intro j hj
  have bound : |t*c j| ≤ 1/3 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg t) (hc j hj)).trans (ht.trans hr')
  linarith [(abs_le.mp bound).1]

private theorem integrate_cut_err (S : Finset κ) (c : κ → ℝ) (b : ι → ℝ) (p : Law ι)
    {r H h m : ℝ} (hr : 0 < r) (hr' : r ≤ 1/3) (hc : ∀ j ∈ S, |c j| ≤ 1)
    (hH : 0 < H) (hh : h ≤ H) (hm : 0 ≤ m) (hb : ∀ i, |b i| ≤ r/2) :
    |p.E (fun i => endpoint S c (b i) * cut H (h + m * (b i)^2)) -
      p.E (fun i => endpoint S c (b i) * (1-(h+m*(b i)^2)/H)^4)| ≤
    (m*r^2/H)^4 * p.E (fun i => endpoint S c (b i)) := by
  rw [Law.sub, ← Law.smul, Law.E, Law.E]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  have pos := cut_endpoint_nonneg S c hr' hc ((hb i).trans (by linarith : r/2 ≤ r))
  rw [← mul_sub, abs_mul, abs_of_nonneg (p.nn _), abs_mul, abs_of_nonneg pos]
  apply mul_le_mul_of_nonneg_left _ (p.nn _)
  simpa only [mul_comm (endpoint S c (b i))] using
    mul_le_mul_of_nonneg_left (cut_poly hH hh hm (hb i)) pos

theorem cut_mix (S : Finset κ) (c : κ → ℝ) (b : ι → ℝ) (p q : Law ι)
    (L : ℕ) {r H h m : ℝ} (hr : 0 < r) (hr' : r ≤ 1/3)
    (hc : ∀ j ∈ S, |c j| ≤ 1) (hH : 0 < H) (hh0 : 0 ≤ h) (hh : h ≤ H)
    (hm : 0 ≤ m) (hmr : m*r^2 ≤ H) (hb : ∀ i, |b i| ≤ r/2)
    (mom : ∀ k ≤ L, p.E (fun i => (b i)^k) = q.E (fun i => (b i)^k)) :
    |p.E (fun i => endpoint S c (b i) * cut H (h + m * (b i)^2)) -
      q.E (fun i => endpoint S c (b i) * cut H (h + m * (b i)^2))| ≤
      32*(1/2:ℝ)^L * ((endpoint S c r + endpoint S c (-r)) *
        Real.exp (2*r^2*∑ j ∈ S, (c j)^2)) +
      (m*r^2/H)^4 * (p.E (fun i => endpoint S c (b i)) +
                     q.E (fun i => endpoint S c (b i))) := by
  let f := fun x : ℝ => endpoint S c x * (1-(h+m*x^2)/H)^4
  obtain ⟨u,hu⟩ := cut_tail S c hr hr' hc hH hh0 hh hm hmr L
  have main := Unified.Mixture.cancel univ b p.wt q.wt L f
    (fun i _ => p.nn i) (fun i _ => q.nn i) p.norm q.norm mom
    ⟨u,fun i _ => hu (b i) (hb i)⟩
  have a := integrate_cut_err S c b p hr hr' hc hH hh hm hb
  have d := integrate_cut_err S c b q hr hr' hc hH hh hm hb
  apply (abs_sub_le _ (p.E (fun i => f (b i))) _).trans
  apply (add_le_add a (abs_sub_le _ (q.E (fun i => f (b i))) _)).trans
  rw [abs_sub_comm (q.E (fun i => f (b i)))]
  exact (add_le_add le_rfl (add_le_add main d)).trans_eq (by ring)

theorem cut_mix_n {n : ℕ} (c : Fin n → ℝ) (b : ι → ℝ) (p q : Law ι)
    (L : ℕ) {r H h m : ℝ} (hr : 0 < r) (hr' : r ≤ 1/8)
    (hc : ∀ j, |c j| ≤ 1) (hH : 0 < H) (hh0 : 0 ≤ h)
    (hm : 0 ≤ m) (hmn : m ≤ n) (hnr : (n:ℝ)*r^2 ≤ H) (hb : ∀ i, |b i| ≤ r/2)
    (mom : ∀ k ≤ L, p.E (fun i => (b i)^k) = q.E (fun i => (b i)^k)) :
    |p.E (fun i => endpoint univ c (b i) * cut H (h + m * (b i)^2)) -
      q.E (fun i => endpoint univ c (b i) * cut H (h + m * (b i)^2))| ≤
      32*(1/2:ℝ)^L * ((endpoint univ c r + endpoint univ c (-r)) *
        Real.exp (2*r^2*∑ j, (c j)^2)) +
      ((n:ℝ)*r^2/H)^4 * (p.E (fun i => endpoint univ c (b i)) +
                         q.E (fun i => endpoint univ c (b i))) := by
  have pos {x : ℝ} (hx : |x| ≤ r) :=
    cut_endpoint_nonneg univ c (by linarith : r ≤ 1/3) (fun j _ => hc j) hx
  have nn (ν : Law ι) : 0 ≤ ν.E (fun i => endpoint univ c (b i)) :=
    (ν.const 0).ge.trans (ν.mono fun i => pos ((hb i).trans (by linarith)))
  have nb := add_nonneg (nn p) (nn q)
  rcases le_total h H with hh|hh
  · have le := mul_le_mul_of_nonneg_right hmn (sq_nonneg r)
    refine (cut_mix univ c b p q L hr (by linarith) (fun j _ => hc j)
      hH hh0 hh hm (le.trans hnr) hb mom).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right le hH.le) 4) nb)
  · have ez (i : ι) := cut_zero hH
      (hh.trans (le_add_of_nonneg_right (mul_nonneg hm (sq_nonneg (b i)))))
    simp only [ez, mul_zero, Law.const, sub_self, abs_zero]
    have pp := pos (abs_of_pos hr).le
    have pm := pos (x := -r) (by rw [abs_neg, abs_of_pos hr])
    exact add_nonneg (mul_nonneg (by positivity)
      (mul_nonneg (add_nonneg pp pm) (exp_pos _).le)) (mul_nonneg (by positivity) nb)

#print axioms cut_mix
#print axioms cut_mix_n
end
end Matched.Center
