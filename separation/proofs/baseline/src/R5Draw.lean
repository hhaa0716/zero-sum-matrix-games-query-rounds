import FrontUpperSetup
namespace RoundBudget
open Real Paper01 Filter Paper01.FrontUpperParameters Paper01.FrontUpperSetup
open scoped Classical
noncomputable section
variable {n R : ℕ} {s q a b δ ξ : ℝ}
open Upper DenseCounts FrontQueryRate
private theorem rounded {v w : ℝ} (hw : 0 ≤ w) (hv : v ≤ w) :
    (⌈v⌉₊ : ℝ) ≤ w+1 :=
  (show (⌈v⌉₊ : ℝ) ≤ ⌈w⌉₊ by exact_mod_cast Nat.ceil_mono hv).trans
    (Nat.ceil_lt_add_one hw).le


def coeff (δ : ℝ) := 4*(4096*(128/δ^2+2+2)/δ+2)+2*(2*(δ⁻¹)^2+1)

/-- Finite-n version of FrontQueryRate.size_bounds. Both clipping exponent
and precision can vary. No asymptotic constants depend on them. -/
theorem draw_bounds (hd : 0<δ) (hb : 0≤b) (hb1 : b≤1)
    (hn4 : (4:ℝ) ≤ n) (hn : 4 ≤ n) (hl : max 1 (-Real.log ξ) ≤ Real.log n) :
    (draws n b δ ξ : ℝ) ≤ coeff δ * (n:ℝ)^b * (Real.log n)^2 ∧
    (DrawCounts.empiricalDraws n δ ξ : ℝ) ≤ coeff δ * Real.log n := by
  let K := 128/δ^2 + 2
  let Q := 4096*(K+2)/δ
  let E := 2*(δ⁻¹)^2 + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  change _ ≤ (4*(Q+2)+2*E) * (n:ℝ)^b * (Real.log n)^2 ∧
    _ ≤ (4*(Q+2)+2*E) * Real.log n
  have hn1 : (1:ℝ) ≤ n := by linarith
  have hnpos : (0:ℝ) < n := by linarith
  have hlog : 1 ≤ Real.log n := (le_max_left ..).trans hl
  have hξ : -Real.log ξ ≤ Real.log n := (le_max_right ..).trans hl
  let L := 2*Real.log n
  let U := (n:ℝ)^b
  have hL : 1≤L := by dsimp [L]; linarith
  have hU : 1≤U := Real.one_le_rpow hn1 hb
  have l4 : Real.log (4*(n:ℝ)) ≤ L := by
    rw [Real.log_mul (by norm_num) hnpos.ne']
    dsimp [L]
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<4) hn4]
  have l3 : Real.log (2*(n:ℝ)+1) ≤ L :=
    (Real.log_le_log (by positivity) (by linarith)).trans l4
  have l2 : Real.log (2*(n:ℝ)) ≤ L :=
    (Real.log_le_log (by positivity) (by linarith)).trans l4
  have l3pos : 0≤Real.log (2*(n:ℝ)+1) := Real.log_nonneg (by linarith)
  have dil : cap n b ≤ 1024*U := clipping_factor_growth (by omega) hb hb1
  have capPos : 0 < cap n b := by unfold cap; positivity
  have net : (ColumnSampling.netSize n δ : ℝ) ≤ K*L := by
    unfold ColumnSampling.netSize
    push_cast
    have id : 4*Real.log (4*(n:ℝ))/(2*(δ/8)^2) =
        (128/δ^2)*Real.log (4*(n:ℝ)) := by field_simp; ring
    rw [id]
    have hh := rounded (show 0≤(128/δ^2)*L by positivity)
      (mul_le_mul_of_nonneg_left l4 (show 0≤128/δ^2 by positivity))
    dsimp [K]
    linarith
  let Y := (ColumnSampling.netSize n δ : ℝ)*Real.log (2*(n:ℝ)+1)+Real.log n-Real.log ξ
  have ybound : Y ≤ (K+2)*L^2 := by
    have prod := mul_le_mul net l3 l3pos (show 0 ≤ K*L by positivity)
    have hll : 0≤L*(L-1) := mul_nonneg (by positivity) (by linarith)
    dsimp only [Y]
    have lint : Real.log n ≤ L := by dsimp [L]; linarith
    nlinarith
  have cr : 0≤U*L^2 := by positivity
  have big : 1≤U*L^2 := one_le_mul_of_one_le_of_one_le hU (one_le_pow₀ hL)
  have raw : Y / (δ/(4*cap n b)) ≤ Q * (U*L^2) := by
    have mult := mul_le_mul_of_nonneg_right ybound (show 0≤4*cap n b/δ by positivity)
    have mult2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left dil (show 0≤(4:ℝ)/δ by positivity))
      (show 0≤(K+2)*L^2 by positivity)
    rw [show Y / (δ/(4*cap n b)) = Y*(4*cap n b/δ) by field_simp]
    refine mult.trans ?_
    dsimp only [Q]
    convert mult2 using 1 <;> ring
  have sample : (draws n b δ ξ : ℝ) ≤ (Q+2)*(U*L^2) := by
    change ((⌈Y / (δ/(4*cap n b))⌉₊ + 1 : ℕ) : ℝ) ≤ _
    push_cast
    linarith [rounded (show 0≤Q*(U*L^2) by positivity) raw]
  have empirical : (DrawCounts.empiricalDraws n δ ξ : ℝ) ≤ E*L := by
    unfold DrawCounts.empiricalDraws
    have lint : -Real.log ξ ≤ L := by dsimp [L]; linarith
    have raw' := mul_le_mul_of_nonneg_left (show Real.log (2*(n:ℝ))-Real.log ξ ≤ 2*L by linarith)
      (sq_nonneg (δ⁻¹))
    have hh := rounded (show 0≤(δ⁻¹)^2*(2*L) by positivity) raw'
    dsimp [E]; linarith
  constructor
  · calc
      _ ≤ _ := sample
      _ = 4*(Q+2)*U*(Real.log n)^2 := by dsimp [L]; ring
      _ ≤ _ := by dsimp [U]; gcongr; linarith
  · calc
      _ ≤ _ := empirical
      _ = 2*E*Real.log n := by dsimp [L]; ring
      _ ≤ _ := by gcongr; linarith


theorem coeff_le (hs : 0<s) {x : ℝ} (hx : (10:ℝ)^20 ≤ x)
    (h : 1 ≤ s*x) : coeff (delta s) ≤ x^4 := by
  have xx : 1≤x := by linarith
  have v : (delta s)⁻¹ ≤ 64*x := by
    unfold delta
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    linarith
  have dp := delta_pos hs
  have dp' : 0 < (delta s)⁻¹ := by positivity
  have id : coeff (delta s) =
      2097152*((delta s)⁻¹)^3 + 4*((delta s)⁻¹)^2 + 65536*(delta s)⁻¹ + 10 := by
    unfold coeff
    simp only [div_eq_mul_inv,←inv_pow]
    ring
  rw [id]
  have v3 := pow_le_pow_left₀ dp'.le v 3
  have v2 := pow_le_pow_left₀ dp'.le v 2
  have a := pow_le_pow_right₀ xx (by decide : 2 ≤ 3)
  have b := pow_le_pow_right₀ xx (by decide : 1 ≤ 3)
  rw [pow_one] at b
  have c := mul_le_mul_of_nonneg_right hx (show 0≤x^3 by positivity)
  linarith only [v,v2,v3,a,b,c,xx]

#print axioms draw_bounds
#print axioms coeff_le
end
end RoundBudget

