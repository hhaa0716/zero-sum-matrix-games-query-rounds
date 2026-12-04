import Mathlib

/-! Resource limits of the single-logarithm Las Vegas protocol after
decoding at width 1/(K+1).  The assembled finite bound is used without
dropping the natural ceiling or replacing log(2n) by log n. -/
namespace Paper01.FareyLasVegasLimits
open Filter
open scoped Topology Asymptotics
noncomputable section

def logN (n : ℕ) : ℝ := Real.log n
def margin (K : ℕ → ℕ) (n : ℕ) : ℝ := Real.sqrt (((K n : ℝ)+1) / logN n)
def batches (K : ℕ → ℕ) (n : ℕ) : ℕ :=
  2 * ⌈(1+margin K n)*((K n : ℝ)+1)⌉₊ + 1
def fee (K : ℕ → ℕ) (n : ℕ) : ℝ :=
  426240 * n * Real.log (2*(n:ℝ)) * ((K n : ℝ)+1)^2 / (margin K n)^2
def strictBudget (n : ℕ) : ℝ := n * (logN n)^3

private theorem log_top : Tendsto logN atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))

private theorem log2_ratio :
    Tendsto (fun n : ℕ => Real.log (2*(n:ℝ))/logN n) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ => (logN n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp log_top
  have h : Tendsto (fun n : ℕ => Real.log 2*(logN n)⁻¹+1) atTop (𝓝 1) := by
    simpa using (hinv.const_mul (Real.log 2)).add_const 1
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ), log_top.eventually_gt_atTop 0] with n hn hl
  have hnr : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Real.log_mul (by norm_num) hnr]
  change Real.log 2*(logN n)⁻¹+1 = (Real.log 2+logN n)/logN n
  field_simp [hl.ne']

private theorem shifted {K : ℕ → ℕ}
    (hk : Tendsto (fun n => (K n : ℝ)/logN n) atTop (𝓝 0)) :
    Tendsto (fun n => ((K n : ℝ)+1)/logN n) atTop (𝓝 0) := by
  have hi : Tendsto (fun n => (logN n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp log_top
  simpa only [add_div, one_div, zero_add] using hk.add hi

theorem margin_zero {K : ℕ → ℕ}
    (hk : Tendsto (fun n => (K n : ℝ)/logN n) atTop (𝓝 0)) :
    Tendsto (margin K) atTop (𝓝 0) := by
  unfold margin
  simpa [Function.comp_def] using
    (Real.continuous_sqrt.tendsto (0:ℝ)).comp (shifted hk)

theorem margin_admissible {K : ℕ → ℕ}
    (hk : Tendsto (fun n => (K n : ℝ)/logN n) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, 0 < margin K n ∧ margin K n ≤ 1 := by
  filter_upwards [log_top.eventually_gt_atTop 0,
    (margin_zero hk).eventually_lt_const (by norm_num : (0:ℝ)<1)] with n hn h
  exact ⟨Real.sqrt_pos.2 (div_pos (by positivity) hn), h.le⟩

theorem batch_ratio {K : ℕ → ℕ}
    (kinf : Tendsto (fun n => (K n : ℝ)) atTop atTop)
    (hk : Tendsto (fun n => (K n : ℝ)/logN n) atTop (𝓝 0)) :
    Tendsto (fun n => (batches K n : ℝ) / K n) atTop (𝓝 2) := by
  have hi : Tendsto (fun n => (K n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp kinf
  have core : Tendsto (fun n => 2*((1+margin K n)*(1+(K n : ℝ)⁻¹))) atTop (𝓝 2) := by
    simpa using (((margin_zero hk).const_add 1).mul (hi.const_add 1)).const_mul 2
  have up : Tendsto (fun n => 2*((1+margin K n)*(1+(K n : ℝ)⁻¹))+3*(K n : ℝ)⁻¹)
      atTop (𝓝 2) := by simpa using core.add (hi.const_mul 3)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' core up
  · filter_upwards [kinf.eventually_gt_atTop 0] with n hn
    have h := Nat.le_ceil ((1+margin K n)*((K n : ℝ)+1))
    rw [le_div_iff₀ hn]
    simp only [batches, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    calc
      _ = 2*((1+margin K n)*((K n : ℝ)+1)) := by field_simp
      _ ≤ _ := by linarith
  · filter_upwards [kinf.eventually_gt_atTop 0] with n hn
    have m : 0 ≤ margin K n := Real.sqrt_nonneg _
    have h := Nat.ceil_lt_add_one (show 0≤(1+margin K n)*((K n : ℝ)+1) by positivity)
    rw [div_le_iff₀ hn]
    simp only [batches, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    calc
      _ ≤ 2*((1+margin K n)*((K n : ℝ)+1))+3 := by linarith
      _ = _ := by field_simp

theorem fee_ratio {K : ℕ → ℕ}
    (hk : Tendsto (fun n => (K n : ℝ)/logN n) atTop (𝓝 0)) :
    Tendsto (fun n => fee K n / strictBudget n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ =>
      426240*((Real.log (2*(n:ℝ))/logN n)*(((K n : ℝ)+1)/logN n))) atTop (𝓝 0) := by
    simpa using (log2_ratio.mul (shifted hk)).const_mul 426240
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ),log_top.eventually_gt_atTop 0] with n hn hx
  have hnr : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hkp : 0 < (K n : ℝ)+1 := by positivity
  simp only [fee, strictBudget, margin, Real.sq_sqrt (div_pos hkp hx).le]
  field_simp [hx.ne',hnr,hkp.ne']

/-- Choosing the margin in advance as a function of the public dimension
and denominator cap makes the fee smaller than *every* fixed strict-budget
coefficient, while retaining leading batch constant two. -/
theorem coefficients {K : ℕ → ℕ}
    (kinf : Tendsto (fun n => (K n : ℝ)) atTop atTop)
    (h : (fun n => (K n : ℝ)) =o[atTop] logN) :
    Tendsto (fun n => (batches K n : ℝ)/K n) atTop (𝓝 2) ∧
    Tendsto (fun n => fee K n/strictBudget n) atTop (𝓝 0) ∧
    ∀ C : ℝ, 0 < C → ∀ᶠ n in atTop, 0 < margin K n ∧ margin K n ≤ 1 ∧ fee K n ≤ C*strictBudget n := by
  have hk := h.tendsto_div_nhds_zero
  refine ⟨batch_ratio kinf hk,fee_ratio hk,?_⟩
  intro C hC
  filter_upwards [margin_admissible hk, (fee_ratio hk).eventually_lt_const hC,
    log_top.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)] with n hm hc hx hn
  have hp : 0 < strictBudget n := by unfold strictBudget; positivity
  exact ⟨hm.1,hm.2,((div_lt_iff₀ hp).mp hc).le⟩

#print axioms coefficients
end
end Paper01.FareyLasVegasLimits
