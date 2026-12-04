import ColumnSampling
import DenseCounts
import NearPolylog
import FrontBudget
import Mathlib.Tactic

/-! The rounded sampling and support-line budgets in a two-scale stage.
The dimension tends to infinity after the precision and the exponent
have been chosen, so the trial count and the per-event confidence are fixed. -/
namespace Paper01.FrontQueryRate
open Filter Upper DenseCounts
noncomputable section

def cap (n : ℕ) (b : ℝ) : ℝ := 2 ^ clippingExponent n b

def draws (n : ℕ) (b δ ξ : ℝ) : ℕ :=
  ColumnSampling.sampleSize n n (cap n b) δ ξ

private theorem rounded {v w : ℝ} (hw : 0 ≤ w) (hv : v ≤ w) :
    (⌈v⌉₊ : ℝ) ≤ w+1 :=
  (show (⌈v⌉₊ : ℝ) ≤ ⌈w⌉₊ by exact_mod_cast Nat.ceil_mono hv).trans
    (Nat.ceil_lt_add_one hw).le

theorem size_bounds {δ ξ b : ℝ} (hd : 0<δ) (hb : 0≤b) (hb1 : b≤1) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
      (draws n b δ ξ : ℝ) ≤ C * (n:ℝ)^b * (Real.log n)^2 ∧
      (DrawCounts.empiricalDraws n δ ξ : ℝ) ≤ C * Real.log n := by
  let K := 128/δ^2 + 2
  let Q := 4096*(K+2)/δ
  let E := 2*(δ⁻¹)^2 + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  refine ⟨4*(Q+2)+2*E, by positivity, ?_⟩
  have tend := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 4, tend.eventually_ge_atTop (max 1 (-Real.log ξ))]
    with n hn hl
  have hn4 : (4:ℝ) ≤ n := by exact_mod_cast hn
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

def queryCap (n T g : ℕ) (a δ ξ : ℝ) : ℕ :=
  T * (g * (2*n*draws n a δ ξ + draws n (1/2) δ ξ * draws n (1/2) δ ξ)
      + g * (2*n*DrawCounts.empiricalDraws n δ ξ))

theorem capped_budget (T g : ℕ) {a δ ξ : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hd : 0 < δ) :
    FrontBudget.ExponentBudget a (fun n => (queryCap n T g a δ ξ : ℝ)) := by
  obtain ⟨C, hC, small⟩ := size_bounds (ξ:=ξ) hd ha ha1
  obtain ⟨D, hD, large⟩ := size_bounds (ξ:=ξ) (b:=(1/2:ℝ)) hd (by norm_num) (by norm_num)
  let K := ((T:ℝ)+1)*((g:ℝ)+1)*(4*C+D^2)
  have hK : 0<K := by dsimp [K]; positivity
  let scaled := fun n : ℕ => (queryCap n T g a δ ξ : ℝ) / (n:ℝ)^a
  have poly : ∀ᶠ n : ℕ in atTop, scaled n ≤ K * (n:ℝ) * (Real.log (2*(n:ℝ)))^4 := by
    have tend := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    filter_upwards [small,large,eventually_ge_atTop 1,tend.eventually_ge_atTop 1]
      with n hs hl hn hone
    have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
    have hn0 : (0:ℝ)<n := by linarith
    let U := (n:ℝ)^a
    let S := (n:ℝ)^(1/2:ℝ)
    let l := Real.log (n:ℝ)
    have hu : 1≤U := Real.one_le_rpow hn1 ha
    have hu0 : 0<U := Real.rpow_pos_of_pos hn0 _
    have hsqr : S*S = n := by
      dsimp [S]
      rw [←Real.rpow_add hn0]
      norm_num
    have hl1 : 1≤l := hone
    have hl0 : 0≤l := by linarith
    have h24 : l^2≤l^4 := (pow_le_pow_right₀ hl1 (by norm_num : 2≤4))
    have h14 : l≤l^4 := by simpa using (pow_le_pow_right₀ hl1 (by norm_num : 1≤4))
    have ds : (draws n a δ ξ : ℝ) ≤ C*U*l^4 :=
      hs.1.trans (mul_le_mul_of_nonneg_left h24 (by positivity))
    have dl := mul_self_le_mul_self (by positivity : (0:ℝ) ≤ draws n (1/2) δ ξ) hl.1
    have square : (draws n (1/2) δ ξ : ℝ) * (draws n (1/2) δ ξ : ℝ) ≤
        D^2*(n:ℝ)*U*l^4 := by
      calc
        _ ≤ (D*S*l^2)*(D*S*l^2) := dl
        _ = D^2*(S*S)*l^4 := by ring
        _ = D^2*(n:ℝ)*l^4 := by rw [hsqr]
        _ ≤ _ := by
          have h := mul_le_mul_of_nonneg_left hu (show 0≤D^2*(n:ℝ)*l^4 by positivity)
          nlinarith only [h]
    have emp : (DrawCounts.empiricalDraws n δ ξ : ℝ) ≤ C*U*l^4 := by
      calc
        _ ≤ C*l := hs.2
        _ ≤ C*l^4 := by gcongr
        _ ≤ _ := by
          have h := mul_le_mul_of_nonneg_left hu (show 0≤C*l^4 by positivity)
          nlinarith only [h]
    have ln2 : l ≤ Real.log (2*(n:ℝ)) := Real.log_le_log hn0 (by linarith)
    change (queryCap n T g a δ ξ : ℝ) / U ≤ _
    apply (div_le_iff₀ hu0).mpr
    unfold queryCap
    push_cast
    calc
      _ ≤ (T:ℝ)*(g*(2*n*(C*U*l^4) + D^2*n*U*l^4) + g*(2*n*(C*U*l^4))) := by gcongr
      _ = (T:ℝ)*g*(4*C+D^2)*n*l^4*U := by ring
      _ ≤ K*n*(Real.log (2*(n:ℝ)))^4*U := by
        dsimp only [K]
        gcongr <;> linarith
  have near := NearPolylog.polylog_nearlinear scaled 4 hK poly
  intro ε hε
  obtain ⟨N,hN⟩ := near ε hε
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1] with n hn hn1
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hb := (div_le_iff₀ (Real.rpow_pos_of_pos hp a)).mp (hN n hn)
  rwa [←Real.rpow_add hp, show 1+ε+a = 1+a+ε by ring] at hb

end
end Paper01.FrontQueryRate
