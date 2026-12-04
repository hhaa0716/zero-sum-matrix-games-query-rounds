import FrontQueryRate

/-! Pointwise sampling costs when the accuracy, confidence and clipping exponent
all vary with matrix dimension. The upper bounds charge every rounded draw. -/
namespace Paper01.DiagonalDraws
open Filter Upper DenseCounts FrontQueryRate
noncomputable section

private theorem rounded {v w : ℝ} (hw : 0 ≤ w) (hv : v ≤ w) :
    (⌈v⌉₊ : ℝ) ≤ w+1 :=
  (show (⌈v⌉₊ : ℝ) ≤ ⌈w⌉₊ by exact_mod_cast Nat.ceil_mono hv).trans
    (Nat.ceil_lt_add_one hw).le

theorem finite {n : ℕ} {b δ ξ H : ℝ} (hn : 4 ≤ n) (hx : 1 ≤ Real.log (n:ℝ))
    (hb : 0 ≤ b) (hb1 : b ≤ 1) (hd : 0 < δ) (hH : 1 ≤ H)
    (hdinv : δ⁻¹ ≤ H * Real.log n) (hξ : -Real.log ξ ≤ Real.log n) :
    (FrontQueryRate.draws n b δ ξ : ℝ) ≤ 3000000*H^3*(n:ℝ)^b*(Real.log n)^5 ∧
    (DrawCounts.empiricalDraws n δ ξ : ℝ) ≤ 6*H^2*(Real.log n)^3 := by
  let K := 128/δ^2 + 2
  let Q := 4096*(K+2)/δ
  let E := 2*(δ⁻¹)^2 + 1
  have hn4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by linarith
  have hnpos : (0:ℝ) < n := by linarith
  have hlog := hx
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
  have hQpos : 0 < Q := by dsimp [Q,K]; positivity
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
  let x : ℝ := Real.log n
  have hx1 : 1 ≤ x := hx
  have hHx : 1 ≤ H*x := one_le_mul_of_one_le_of_one_le hH hx1
  have hinv : 0 ≤ δ⁻¹ := (inv_pos.mpr hd).le
  have hsq : (δ⁻¹)^2 ≤ (H*x)^2 := pow_le_pow_left₀ hinv hdinv 2
  have hx2 : 1 ≤ (H*x)^2 := one_le_pow₀ hHx
  have hx3 : 1 ≤ (H*x)^3 := one_le_pow₀ hHx
  have hK' : K + 2 ≤ 132 * (H*x)^2 := by
    dsimp [K]
    rw [div_eq_mul_inv, ← inv_pow]
    linarith only [hsq, hx2]
  have hQ' : Q ≤ 540672 * (H*x)^3 := by
    dsimp only [Q]
    rw [div_eq_mul_inv]
    calc
      _ ≤ (4096 * (132*(H*x)^2)) * (H*x) := by
        apply mul_le_mul _ hdinv hinv (by positivity)
        exact mul_le_mul_of_nonneg_left hK' (by norm_num)
      _ = _ := by ring
  have hQ : Q+2 ≤ 750000 * (H*x)^3 := by linarith only [hQ',hx3]
  have hE : E ≤ 3*(H*x)^2 := by dsimp [E]; linarith only [hsq,hx2]
  constructor
  · calc
      _ ≤ (Q+2)*(U*L^2) := sample
      _ ≤ (750000*(H*x)^3)*(U*L^2) := mul_le_mul_of_nonneg_right hQ (by positivity)
      _ = _ := by dsimp only [U,L,x]; ring
  · calc
      _ ≤ E*L := empirical
      _ ≤ (3*(H*x)^2)*L := mul_le_mul_of_nonneg_right hE (by linarith)
      _ = _ := by dsimp only [L,x]; ring

end
end Paper01.DiagonalDraws
