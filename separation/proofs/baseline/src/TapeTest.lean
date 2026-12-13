import Policy
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Conditional reduction from a common finite mixture description of each
hybrid to a test on the joint tape and transcript. No independence of the
test and transcript is required. -/
namespace Posterior.Records
open Finset Real Unified MeasureTheory
noncomputable section

variable {n N L : ℕ} {r θ : ℝ} {τ κ ι : Type} [DecidableEq τ]

/-- The remaining row parameters have the same finite distribution in each
pair of neighboring hybrids. Only the selected row changes its prior. -/
def Link (n N : ℕ) (r θ : ℝ) (T : Finset τ)
    (X : Finset κ) (b p q : κ → ℝ) (I : Finset ι) (f g : τ → ℝ) : Prop :=
  ∃ (m : ι → ℝ) (D : ι → τ → ℝ) (Y U : ι → τ → State n),
    (∀ i ∈ I, 0 ≤ m i) ∧ (∑ i ∈ I, m i = 1) ∧
    (∀ i ∈ I, Experiment (D i) (Y i) (U i) r N T) ∧
    (∀ a ∈ T, f a = ∑ i ∈ I, m i * ∑ j ∈ X, p j * prob (D i) (Y i) (U i) θ (b j) a) ∧
    (∀ a ∈ T, g a = ∑ i ∈ I, m i * ∑ j ∈ X, q j * prob (D i) (Y i) (U i) θ (b j) a)

theorem test (T : Finset τ) (X : Finset κ) (b p q : κ → ℝ) (I : Finset ι)
    (hθ : 0 < θ) (hθ1 : θ < 1) (hr : 0 < r) (hr' : r ≤ 1/8)
    (hb : ∀ x ∈ X, |b x| ≤ r/2)
    (hp : ∀ x ∈ X, 0 ≤ p x) (hq : ∀ x ∈ X, 0 ≤ q x)
    (mp : ∑ x ∈ X, p x = 1) (mq : ∑ x ∈ X, q x = 1)
    (mom : ∀ k ≤ L, ∑ x ∈ X, p x * (b x)^k = ∑ x ∈ X, q x * (b x)^k)
    (scale : exp (2*r^2*(8*n*θ^2) + 1024*r^4*N*θ) ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Ω → ℕ → τ → ℝ) (accept : Ω → τ → ℝ) (ha : ∀ w a, |accept w a| ≤ 1)
    (chain : ∀ w i, i < n → Link n N r θ T X b p q I (P w i) (P w (i+1)))
    (integrable₀ : Integrable (fun w => ∑ a ∈ T, accept w a * P w 0 a) μ)
    (integrable₁ : Integrable (fun w => ∑ a ∈ T, accept w a * P w n a) μ) :
    |(∫ w, (∑ a ∈ T, accept w a * P w 0 a) ∂μ) -
      (∫ w, (∑ a ∈ T, accept w a * P w n a) ∂μ)| ≤ 4*(n:ℝ)^2*(1/2:ℝ)^L := by
  have single (w : Ω) (k : ℕ) (hk : k < n) :
      ∑ a ∈ T, |P w k a - P w (k+1) a| ≤ 4*n*(1/2:ℝ)^L := by
    obtain ⟨m,D,Y,U,hm,sm,ok,hf,hg⟩ := chain w k hk
    let F (u : κ → ℝ) (i : ι) (a : τ) :=
      ∑ j ∈ X, u j * prob (D i) (Y i) (U i) θ (b j) a
    have e := Mixture.average_l1 I m T (F p) (F q) hm sm (fun i hi =>
      policy_l1 (ok i hi) X b p q L hθ hθ1 hr hr' hb hp hq mp mq mom scale)
    apply le_trans _ e
    exact le_of_eq (sum_congr rfl (fun a hx => by rw [hf a hx,hg a hx]))
  have bound (w : Ω) : |(∑ a ∈ T, accept w a * P w 0 a) -
      (∑ a ∈ T, accept w a * P w n a)| ≤ 4*(n:ℝ)^2*(1/2:ℝ)^L := by
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    refine le_trans ?_ (Mixture.hybrid_l1 L T n (P w) (single w))
    apply sum_le_sum
    intro a _
    rw [← mul_sub, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (ha w a)
  rw [← integral_sub integrable₀ integrable₁,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫ _ : Ω, (4*(n:ℝ)^2*(1/2:ℝ)^L) ∂μ :=
      integral_mono (integrable₀.sub integrable₁).norm (integrable_const _)
        (fun w => by rw [Real.norm_eq_abs]; exact bound w)
    _ = _ := by simp

/-- A finite sufficient condition for the scalar scale premise in test. -/
theorem finite_scale {s B : ℝ} (hs : 0 < s) (hB : 0 < B) (hn : 1 ≤ (n:ℝ))
    (radius : r = 2*B*s) (prior : θ = 100 * log n / (n*s^2))
    (cap : (N:ℝ) ≤ (n:ℝ)/(10^9 * B^4*s^2))
    (wide : 1280000*B^2*log n ≤ n*s^2) :
    exp (2*r^2*(8*n*θ^2) + 1024*r^4*N*θ) ≤ n := by
  have hn0 : 0 < (n:ℝ) := by linarith
  have hl := Real.log_nonneg hn
  have ht : 0 ≤ θ := by rw [prior]; positivity
  have h1 : 2*r^2*(8*n*θ^2) ≤ log n / 2 := by
    rw [radius,prior]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right wide hl]
  have h2 : 1024*r^4*N*θ ≤ (2048/1250000)*log n := by
    calc
      _ ≤ 1024*r^4*((n:ℝ)/(10^9 * B^4*s^2))*θ := by gcongr
      _ = _ := by rw [radius,prior]; field_simp; ring
  apply le_trans _ (Real.exp_log hn0).le
  exact Real.exp_le_exp.mpr (by linarith)

theorem tail {n : ℕ} (hn : 1 ≤ (n:ℝ)) (hL : 40 * log n ≤ L) :
    4*(n:ℝ)^2*(1/2:ℝ)^L ≤ 4/(n:ℝ)^3 := by
  have hn0 : 0 < (n:ℝ) := by linarith
  have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1/2)
  have h : (1/2:ℝ)^L ≤ 1/(n:ℝ)^5 := by
    rw [← Real.exp_log (by norm_num : (0:ℝ)<1/2),← Real.exp_nat_mul]
    apply le_trans _ (Real.exp_log (show 0 < 1/(n:ℝ)^5 by positivity)).le
    rw [Real.log_div one_ne_zero (by positivity : (n:ℝ)^5 ≠ 0),Real.log_one,Real.log_pow]
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith [Real.log_nonneg hn,show (0:ℝ) ≤ L by positivity]
  refine (mul_le_mul_of_nonneg_left h (show 0 ≤ 4*(n:ℝ)^2 by positivity)).trans_eq ?_
  field_simp

#print axioms finite_scale
#print axioms tail
#print axioms test
end
end Posterior.Records

