import GapCertSampling

/-! Explicit integer sample costs for the stratified validator. -/
namespace Paper01.GapCertCount
open GapCertSampling
noncomputable section

theorem exact_count {n : ℕ} (hn : 0 < n) (τ : ℝ) {δ : ℝ} (hd : 0 < δ) :
    count n τ δ = ⌈τ⁻¹ ^ 2 * Real.log (8*(n:ℝ)/δ)⌉₊ := by
  unfold count DrawCounts.empiricalDraws
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [← Real.log_div (by positivity) (by positivity)]
  have eq : (2*(n:ℝ))/(δ/4) = 8*n/δ := by ring
  rw [eq]

theorem count_bound {n : ℕ} (hn : 0 < n) (τ : ℝ) {δ : ℝ}
    (hd : 0 < δ) (hd1 : δ ≤ 1) :
    (count n τ δ:ℝ) ≤ 1+ τ⁻¹^2 * Real.log (8*(n:ℝ)/δ) := by
  rw [exact_count hn τ hd]
  have hnat : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hratio : 1 ≤ 8*(n:ℝ)/δ := (le_div_iff₀ hd).2 (by linarith)
  linarith only [(Nat.ceil_lt_add_one (mul_nonneg (sq_nonneg τ⁻¹)
    (Real.log_nonneg hratio))).le]

/-- With (τ=e/(16ρ)), (e=1/(4x)), (ρ=10B/x) and
(δ=\exp(-p\log x)), each sample list has size (O_p(1+B^2 x)).
The estimate holds for any real nonnegative confidence exponent. -/
theorem inverse_log {n : ℕ} (hn : 0 < n) {B p : ℝ} (hp : 0 ≤ p)
    (hx : 1 ≤ Real.log (n:ℝ)) :
    let x := Real.log (n:ℝ)
    (count n (1/(640*B)) (Real.exp (-p*Real.log x)):ℝ) ≤
      1+409600*B^2*(p+4)*x := by
  dsimp only
  let x := Real.log (n:ℝ)
  let δ := Real.exp (-p*Real.log x)
  have hxn : 1 ≤ x := hx
  have nx : (0:ℝ) < n := by exact_mod_cast hn
  have bδ : 0 < δ := Real.exp_pos _
  have δ1 : δ ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp) (Real.log_nonneg hxn))
  have l8 : Real.log 8 ≤ 3 := by
    rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have logbound : Real.log (8*(n:ℝ)/δ) ≤ (p+4)*x := by
    rw [Real.log_div (by positivity) bδ.ne',Real.log_mul (by norm_num) nx.ne']
    change Real.log 8+x-Real.log (Real.exp _) ≤ _
    rw [Real.log_exp]
    have lx : Real.log x ≤ x := by linarith only [Real.log_le_sub_one_of_pos (by linarith : 0<x)]
    nlinarith only [mul_le_mul_of_nonneg_left lx hp, l8,hxn]
  have cap := count_bound hn (1/(640*B)) bδ δ1
  change (count n (1/(640*B)) δ:ℝ) ≤ _
  have prec : (1/(640*B))⁻¹^2 = 409600*B^2 := by simp only [one_div,inv_inv]; ring
  rw [prec] at cap
  nlinarith only [cap,mul_le_mul_of_nonneg_left logbound (show 0≤409600*B^2 by positivity)]

end
end Paper01.GapCertCount

#print axioms Paper01.GapCertCount.exact_count
#print axioms Paper01.GapCertCount.inverse_log
