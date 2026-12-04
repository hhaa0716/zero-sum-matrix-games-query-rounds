import TightParams

namespace Paper01.TightParams
noncomputable section
open Filter

theorem finite {n : ℕ} (hn : 24 ≤ n) (hx : 1 ≤ x n) :
    0 < s n ∧ s n ≤ 1 ∧ 0 < width n ∧ 0 < blocks n ∧
    1 ≤ envelope n ∧
    48*(steps n : ℝ)*envelope n ≤ (draws n : ℝ) ∧
    128 * Real.log (6*(2*(n:ℝ))^2) / (s n)^2 ≤ (steps n:ℝ) := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hx0 : 0 < x n := by linarith
  have hs : 0 < s n := one_div_pos.mpr hx0
  have hs1 : s n ≤ 1 := by unfold s; exact (div_le_iff₀ hx0).2 (by linarith)
  have hw : (x n)^2 ≤ (width n:ℝ) := Nat.le_ceil _
  have hb : 1024*x n ≤ (blocks n:ℝ) := Nat.le_ceil _
  have hW : 0 < width n := by exact_mod_cast (show 0<(width n:ℝ) by nlinarith [sq_pos_of_pos hx0])
  have hB : 0 < blocks n := by exact_mod_cast (show 0<(blocks n:ℝ) by linarith)
  have hen : 1 ≤ envelope n := one_le_pow₀ (by unfold eta; linarith : 1 ≤ 1 + eta n)
  refine ⟨hs, hs1, hW, hB, hen, Nat.le_ceil _, ?_⟩
  have h24 : Real.log (24:ℝ) ≤ x n :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hl : Real.log (6*(2*(n:ℝ))^2) ≤ 3*x n := by
    rw [show 6*(2*(n:ℝ))^2 = 24*(n:ℝ)^2 by ring,
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    change Real.log 24 + _ * x n ≤ 3*x n
    norm_num
    linarith
  have hprod := mul_le_mul hb hw (sq_nonneg (x n)) (Nat.cast_nonneg (blocks n))
  unfold steps
  push_cast
  calc
    128 * Real.log (6*(2*(n:ℝ))^2) / (s n)^2 =
        128 * Real.log (6*(2*(n:ℝ))^2) * (x n)^2 := by unfold s; field_simp
    _ ≤ 128 * (3*x n) * (x n)^2 := by gcongr
    _ ≤ (1024*x n) * (x n)^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ ≤ _ := hprod

private theorem size_bounds {n : ℕ} (hx : 1 ≤ x n) :
    (width n:ℝ) ≤ 2*(x n)^2 ∧ (blocks n:ℝ) ≤ 1025*x n ∧
    (steps n:ℝ) ≤ 2050*(x n)^3 ∧ envelope n ≤ Real.exp (x n/4) ∧
    (draws n:ℝ) ≤ 98500*(x n)^3*Real.exp (x n/4) := by
  have hx0 : 0 < x n := by linarith
  have hx2 : 1 ≤ (x n)^2 := one_le_pow₀ hx
  have hx3 : 1 ≤ (x n)^3 := one_le_pow₀ hx
  have hw := (Nat.ceil_lt_add_one (sq_nonneg (x n))).le
  change (width n:ℝ) ≤ _ at hw
  have hb := (Nat.ceil_lt_add_one (show 0≤1024*x n by positivity)).le
  change (blocks n:ℝ) ≤ _ at hb
  have hw' : (width n:ℝ) ≤ 2*(x n)^2 := by linarith
  have hb' : (blocks n:ℝ) ≤ 1025*x n := by linarith
  have ht : (steps n:ℝ) ≤ 2050*(x n)^3 := by
    unfold steps
    push_cast
    calc
      _ ≤ (1025*x n)*(2*(x n)^2) := by gcongr
      _ = _ := by ring
  have heta : 0 ≤ eta n := by unfold eta s; positivity
  have hen0 : 0 ≤ envelope n := pow_nonneg (by linarith : 0 ≤ 1 + eta n) _
  have hen : envelope n ≤ Real.exp (x n/4) := by
    unfold envelope
    calc
      _ ≤ (Real.exp (eta n))^(width n) := by
        gcongr
        linarith [Real.add_one_le_exp (eta n)]
      _ = Real.exp ((width n:ℝ) * eta n) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        calc
          _ ≤ (2*(x n)^2)*eta n := mul_le_mul_of_nonneg_right hw' heta
          _ = _ := by unfold eta s; field_simp; ring
  have hE : 1 ≤ Real.exp (x n /4) := by
    rw [Real.one_le_exp_iff]; positivity
  have hxE : 1 ≤ (x n)^3*Real.exp (x n/4) := one_le_mul_of_one_le_of_one_le hx3 hE
  refine ⟨hw',hb',ht,hen,?_⟩
  have hd := (Nat.ceil_lt_add_one (show 0 ≤ 48*(steps n:ℝ)*envelope n by positivity)).le
  change (draws n:ℝ) ≤ _ at hd
  calc
    _ ≤ 48*(steps n:ℝ)*envelope n + 1 := hd
    _ ≤ 48*(2050*(x n)^3)*Real.exp (x n/4) + 1 := by gcongr
    _ ≤ _ := by nlinarith only [hxE]

theorem tail_budget {n : ℕ} (hn : 24 ≤ n) (hx : 1 ≤ x n) :
    0 < draws n ∧ (2*(steps n:ℝ))*(envelope n / (draws n:ℝ)) ≤ 1/24 := by
  obtain ⟨_,_,hw,hb,hen,hd,_⟩ := finite hn hx
  have ht : 0 < (steps n:ℝ) := by exact_mod_cast Nat.mul_pos hb hw
  have hdraw : 0 < (draws n:ℝ) := by
    apply lt_of_lt_of_le _ hd
    have : 0 < envelope n := by linarith
    positivity
  refine ⟨by exact_mod_cast hdraw, ?_⟩
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hdraw).2
  linarith only [hd]

private theorem absorb : ∀ᶠ n : ℕ in atTop, (x n)^8 ≤ Real.exp (x n/2) := by
  have hx : Tendsto x atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht : Tendsto (fun n => x n/2) atTop atTop := hx.atTop_div_const (by norm_num)
  have hz := ((Real.tendsto_exp_div_pow_atTop 8).comp ht).eventually_ge_atTop (256:ℝ)
  filter_upwards [hx.eventually_gt_atTop (0:ℝ),hz] with n hn h
  change 256 ≤ Real.exp (x n/2) / (x n/2)^8 at h
  have ht' := (le_div_iff₀ (show 0<(x n/2)^8 by positivity)).mp h
  rw [show 256*(x n/2)^8 = (x n)^8 by ring] at ht'
  exact ht'

theorem resources : ∀ᶠ n : ℕ in atTop,
    (rounds n:ℝ) ≤ 2050*x n ∧
    (paid n:ℝ) ≤ (1025*(2*98500)^2+4100 : ℝ) * n * (x n)^3 := by
  have hx : Tendsto x atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hx.eventually_ge_atTop 1, absorb, eventually_ge_atTop 1] with n hn hpow hn1
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hx0 : 0 < x n := by linarith
  obtain ⟨hw,hb,ht,_,hd⟩ := size_bounds hn
  have exp_square : (Real.exp (x n/4))^2 = Real.exp (x n/2) := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num; ring
  have hsum : Real.exp (x n/2)*Real.exp (x n/2) = (n:ℝ) := by
    rw [← Real.exp_add,show x n/2+x n/2=x n by ring, x, Real.exp_log hn0]
  constructor
  · unfold rounds
    push_cast
    linarith
  · unfold paid
    push_cast
    rw [mul_add]
    have hlines : (blocks n:ℝ) * (2*(n:ℝ)*width n) ≤ 4100*n*(x n)^3 := by
      calc
        _ = (2*(n:ℝ))*(steps n:ℝ) := by unfold steps; push_cast; ring
        _ ≤ (2*(n:ℝ))*(2050*(x n)^3) := by gcongr
        _ = _ := by ring
    have hrect : (blocks n:ℝ)*((width n:ℝ)*(draws n:ℝ))^2 ≤
        (1025*(2*98500)^2:ℝ)*n*(x n)^3 := by
      calc
        _ ≤ (1025*x n) * (2*(x n)^2 * (98500*(x n)^3*Real.exp (x n/4)))^2 := by
          gcongr
        _ = (1025*(2*98500)^2)*(x n)^3*((x n)^8*(Real.exp (x n/4))^2) := by ring
        _ ≤ (1025*(2*98500)^2)*(x n)^3*(Real.exp (x n/2)*(Real.exp (x n/4))^2) := by gcongr
        _ = _ := by rw [exp_square,hsum]; ring
    linarith only [hlines,hrect]

#print axioms finite
#print axioms tail_budget
#print axioms resources
end
end Paper01.TightParams
