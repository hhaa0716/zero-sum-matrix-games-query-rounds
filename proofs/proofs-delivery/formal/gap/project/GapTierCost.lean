import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! Hard query and batch accounting for the proposed multiscale schedule. No
correctness of its sampled certificates is assumed or asserted in this file. -/
namespace Paper01.GapTierCost
open Filter
noncomputable section

def x (n : ℕ) : ℝ := Real.log n
def y (n : ℕ) : ℝ := Real.log (x n)
def steps (K : ℝ) (n : ℕ) := ⌈K * (x n / Real.sqrt (y n))⌉₊
def thresholds (K : ℝ) (n : ℕ) := ⌈K * Real.sqrt (y n)⌉₊
def layers (K : ℝ) (n : ℕ) := ⌈K * y n⌉₊
def draws (K t : ℝ) (n : ℕ) := ⌈K * Real.exp (2*t) * x n ^ 2 * y n ^ 3⌉₊
def small (eps K : ℝ) (n : ℕ) := draws K ((eps/8) * y n) n
def large (K : ℝ) (n : ℕ) := draws K (x n / 10) n
def cut (K : ℝ) (n : ℕ) := ⌈K * x n ^ 2 * Real.sqrt (y n)⌉₊
def coarsePaid (K : ℝ) (n : ℕ) := ⌈K * n * x n ^ 3 / y n⌉₊

def paid (eps K : ℝ) (n : ℕ) := min (n^2) <| coarsePaid K n +
  thresholds K n * steps K n * (2*n*small eps K n + (layers K n * large K n)^2 + 2*n*cut K n)
def rounds (K : ℝ) (n : ℕ) := steps K n + 2 * steps K n

private theorem log_power {r : ℝ} (hr : 0<r) (k : ℕ) :
    ∀ᶠ u : ℝ in atTop, (Real.log u)^k ≤ u^r := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hr).def (show (0:ℝ)<1 by norm_num)
  filter_upwards [h, eventually_ge_atTop (0:ℝ)] with u hu hpos
  have h' : |(Real.log u)^k| ≤ |u^r| := by
    simpa only [Real.rpow_natCast, Real.norm_eq_abs, one_mul] using hu
  exact (le_abs_self _).trans (h'.trans_eq (abs_of_nonneg (Real.rpow_nonneg hpos _)))

private theorem ceil_two {v : ℝ} (hv : 1≤v) : (⌈v⌉₊ : ℝ) ≤ 2*v := by
  have h := Nat.ceil_lt_add_one (by linarith : 0≤v)
  linarith

/-- The small tier costs only one power of `n` in its scans. -/
theorem finite_cost {eps K : ℝ} {n : ℕ} (he : 0<eps) (hK : 1≤K)
    (hn : 1≤(n:ℝ)) (hx : 1≤x n) (hy : 1≤y n) (hyx : y n ≤ x n)
    (habs : y n ^ 3 ≤ (x n)^(eps/2))
    (hpoly : x n ^ 12 ≤ (n:ℝ)^(3/5:ℝ)) :
    (paid eps K n : ℝ) ≤ (2*K + 4*K^2*(8*K + 16*K^4)) * (n:ℝ) * (x n)^(3+eps) ∧
    (rounds K n : ℝ) ≤ 6*K*(x n / Real.sqrt (y n)) := by
  let X := x n
  let Y := y n
  let N := (n:ℝ)
  have hX : 1 ≤ X := hx
  have hY : 1 ≤ Y := hy
  have hN : 1 ≤ N := hn
  have hXpos : 0<X := by linarith
  have hNpos : 0<N := by linarith
  have hKpos : 0<K := by linarith
  have hS : 1≤Real.sqrt Y := Real.one_le_sqrt.mpr hY
  have hSpos : 0<Real.sqrt Y := by linarith
  have hSY : Real.sqrt Y ≤ Y := by nlinarith [Real.sq_sqrt (show 0≤Y by linarith), sq_nonneg (Real.sqrt Y-1)]
  have hSX : Real.sqrt Y ≤ X := hSY.trans hyx
  have ratio : 1 ≤ X/Real.sqrt Y := (one_le_div hSpos).mpr hSX
  have ht : (steps K n:ℝ) ≤ 2*(K*(X/Real.sqrt Y)) := ceil_two (one_le_mul_of_one_le_of_one_le hK ratio)
  have hm : (thresholds K n:ℝ) ≤ 2*(K*Real.sqrt Y) := ceil_two (one_le_mul_of_one_le_of_one_le hK hS)
  have hh : (layers K n:ℝ) ≤ 2*(K*Y) := ceil_two (one_le_mul_of_one_le_of_one_le hK hY)
  have hmt : (thresholds K n:ℝ)*(steps K n:ℝ) ≤ 4*K^2*X := by
    calc
      _ ≤ (2*(K*Real.sqrt Y))*(2*(K*(X/Real.sqrt Y))) := mul_le_mul hm ht (by positivity) (by positivity)
      _ = _ := by field_simp; ring
  have ex0 : Real.exp (2 * ((eps/8)*y n)) = X^(eps/4) := by
    rw [Real.rpow_def_of_pos hXpos]; unfold y; dsimp [X]; congr 1; ring
  have exH : Real.exp (2*(x n/10)) = N^(1/5:ℝ) := by
    rw [Real.rpow_def_of_pos hNpos]; unfold x; dsimp [N]; congr 1; ring
  have eplus : 1≤X^(eps/4) := Real.one_le_rpow hX (by linarith)
  have nplus : 1≤N^(1/5:ℝ) := Real.one_le_rpow hN (by norm_num)
  have hs : (small eps K n:ℝ) ≤ 2*(K*X^(eps/4)*X^2*Y^3) := by
    unfold small draws; rw [ex0]; apply ceil_two; change 1≤K*X^(eps/4)*X^2*Y^3; bound
  have hl : (large K n:ℝ) ≤ 2*(K*N^(1/5:ℝ)*X^2*Y^3) := by
    unfold large draws; rw [exH]; apply ceil_two; change 1≤K*N^(1/5:ℝ)*X^2*Y^3; bound
  have hk : (cut K n:ℝ) ≤ 2*(K*X^2*Real.sqrt Y) := by
    apply ceil_two; change 1≤K * X^2 * Real.sqrt Y; bound
  have hex : X^(eps/4)*Y^3 ≤ X^eps := by
    calc
      _ ≤ X^(eps/4)*X^(eps/2) := by gcongr
      _ = X^(eps/4 + eps/2) := (Real.rpow_add hXpos _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have h1e : 1≤X^(eps/4) := eplus
  have hse : Real.sqrt Y ≤ X^eps := by
    calc
      _ ≤ Y^3 := hSY.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hY) (show 0≤Y*Y+Y by positivity)])
      _ ≤ X^(eps/4)*Y^3 := le_mul_of_one_le_left (by positivity) h1e
      _ ≤ _ := hex
  have exp2 : X^2 * X^eps = X^(2+eps) := by rw [Real.rpow_add hXpos]; norm_num
  have hs' : (small eps K n:ℝ) ≤ 2*K*X^(2+eps) := by
    apply hs.trans
    calc
      _ = 2*K*X^2*(X^(eps/4)*Y^3) := by ring
      _ ≤ 2*K*X^2*X^eps := by gcongr
      _ = _ := by rw [←exp2]; ring
  have hk' : (cut K n:ℝ) ≤ 2*K*X^(2+eps) := by
    apply hk.trans
    calc
      _ ≤ 2*(K*X^2*X^eps) := by gcongr
      _ = _ := by rw [←exp2]; ring
  have rad : (layers K n:ℝ)*(large K n:ℝ) ≤ 4*K^2*N^(1/5:ℝ)*X^6 := by
    calc
      _ ≤ (2*(K*Y))*(2*(K*N^(1/5:ℝ)*X^2*Y^3)) := mul_le_mul hh hl (by positivity) (by positivity)
      _ ≤ (2*(K*X))*(2*(K*N^(1/5:ℝ)*X^2*X^3)) := by gcongr
      _ = _ := by ring
  have rect : ((layers K n:ℝ)*(large K n:ℝ))^2 ≤ 16*K^4*N := by
    calc
      _ ≤ (4*K^2*N^(1/5:ℝ)*X^6)^2 := by gcongr
      _ = 16*K^4*(N^(1/5:ℝ)*N^(1/5:ℝ))*X^12 := by ring
      _ ≤ 16*K^4*(N^(1/5:ℝ)*N^(1/5:ℝ))*N^(3/5:ℝ) := by gcongr
      _ = _ := by rw [←Real.rpow_add hNpos, mul_assoc, ←Real.rpow_add hNpos]; norm_num
  have hx2e : 1≤X^(2+eps) := Real.one_le_rpow hX (by linarith)
  have rx : 16*K^4*N ≤ 16*K^4*N*X^(2+eps) := le_mul_of_one_le_right (by positivity) hx2e
  have whole : 2*N*(small eps K n:ℝ) + ((layers K n:ℝ)*(large K n:ℝ))^2 + 2*N*(cut K n:ℝ) ≤
      (8*K+16*K^4)*N*X^(2+eps) := by
    calc
      _ ≤ 2*N*(2*K*X^(2+eps)) + 16*K^4*N*X^(2+eps) + 2*N*(2*K*X^(2+eps)) := by gcongr; exact rect.trans rx
      _ = _ := by ring
  have hcoarse : (coarsePaid K n:ℝ) ≤ 2*K*N*X^(3+eps) := by
    have hlow : 1 ≤ K*N*X^3/Y := by
      apply (one_le_div (show 0<Y by linarith)).mpr
      calc
        Y ≤ X := hyx
        _ ≤ X^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hX) (show 0≤X*X+X by positivity)]
        _ ≤ K*N*X^3 := le_mul_of_one_le_left (by positivity) (by bound)
    have hpow : X^3 ≤ X^(3+eps) := by
      have h := Real.rpow_le_rpow_of_exponent_le hX (show (3:ℝ)≤3+eps by linarith)
      norm_num at h ⊢; exact h
    calc
      _ ≤ 2*(K*N*X^3/Y) := ceil_two hlow
      _ ≤ 2*(K*N*X^3) := by gcongr; exact div_le_self (by positivity) hY
      _ ≤ 2*(K*N*X^(3+eps)) := by gcongr
      _ = _ := by ring
  have exp3 : X*X^(2+eps) = X^(3+eps) := by
    calc
      _ = X^(1:ℝ)*X^(2+eps) := by rw [Real.rpow_one]
      _ = X^(1+(2+eps)) := (Real.rpow_add hXpos _ _).symm
      _ = _ := by congr 1; ring
  constructor
  · have raw := min_le_right (n^2) (coarsePaid K n + thresholds K n * steps K n *
        (2*n*small eps K n + (layers K n * large K n)^2 + 2*n*cut K n))
    change paid eps K n ≤ _ at raw
    have raw' := (Nat.cast_le (α:=ℝ)).mpr raw
    push_cast at raw'
    apply raw'.trans
    change (coarsePaid K n:ℝ) + (thresholds K n:ℝ)*(steps K n:ℝ)*_ ≤ _
    calc
      _ ≤ 2*K*N*X^(3+eps) + (4*K^2*X)*((8*K+16*K^4)*N*X^(2+eps)) := add_le_add hcoarse (mul_le_mul hmt whole (by positivity) (by positivity))
      _ = _ := by change _ = _ * N * X^(3+eps); rw [←exp3]; ring
  · unfold rounds; push_cast; dsimp only [X,Y] at ht; linarith

/-- The factor in the budget exponent is fixed before taking the dimension
to infinity. This is a theorem about caps and horizons only. -/
theorem schedule_rate (eps K : ℝ) (he : 0<eps) (hK : 1≤K) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
      (paid eps K n : ℝ) ≤ C * n * (Real.log n)^(3+eps) ∧
      (rounds K n : ℝ) ≤ 6*K*(Real.log n / Real.sqrt (Real.log (Real.log n))) := by
  let F := 2*K + 4*K^2*(8*K+16*K^4)
  refine ⟨F, by dsimp [F]; positivity, ?_⟩
  have hx := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hy := Real.tendsto_log_atTop.comp hx
  have hp := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (log_power (by norm_num : 0<(3/5:ℝ)) 12)
  have hs := hx.eventually (log_power (by linarith : 0<eps/2) 3)
  filter_upwards [eventually_ge_atTop 1, hx.eventually_ge_atTop 1, hy.eventually_ge_atTop 1, hs, hp] with n hn hX hY hA hB
  have hyx : y n ≤ x n := Real.log_le_self (le_trans zero_le_one hX)
  exact finite_cost he hK (by exact_mod_cast hn) hX hY hyx hA hB

#print axioms schedule_rate
end
end Paper01.GapTierCost
