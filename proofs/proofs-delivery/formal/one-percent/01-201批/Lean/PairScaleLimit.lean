import NearModel
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The residual terms in the two-set terminal construction vanish along
the cofinal dimensions N^4950. A fixed exponent 1/4950 in the near-linear
budget pays for the Markov truncation and leaves a power of N to spare. -/
namespace Paper01.PairScaleLimit

open Filter
open scoped Topology
set_option exponentiation.threshold 6000

theorem dimensions_cofinal : Tendsto (fun N : ℕ => N^4950) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ tendsto_id
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
  exact le_self_pow₀ hN (by decide : 4950 ≠ 0)

theorem capped_budget {q : ℕ → ℝ} (hq : NearModel.NearLinear q) :
    ∀ᶠ N : ℕ in atTop, ⌈12*q (N^4950)⌉₊ ≤ 12*(N^4950)*N := by
  obtain ⟨M,hM⟩ := hq (1/4950) (by norm_num)
  filter_upwards [dimensions_cofinal.eventually_ge_atTop M] with N hN
  have bound := hM (N^4950) hN
  have score : (((N^4950:ℕ):ℝ))^(1+1/4950:ℝ) = (N:ℝ)^4950*N := by
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg N),
      show ((4950:ℕ):ℝ)*(1+1/4950) = (4951:ℕ) by norm_num, Real.rpow_natCast, pow_succ]
  rw [score] at bound
  apply Nat.ceil_le.mpr
  push_cast
  linarith

theorem collision_tendsto {q : ℕ → ℝ} (hq : NearModel.NearLinear q) (C : ℝ) (hc : 0 ≤ C) :
    Tendsto (fun N : ℕ => (⌈12*q (N^4950)⌉₊:ℝ) * (C / ((N:ℝ)^4950 * N^2)))
      atTop (𝓝 0) := by
  have small : Tendsto (fun N : ℕ => (12*C)*(1/(N:ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (12*C)
  apply squeeze_zero' _ _ small
  · filter_upwards with N
    positivity
  · filter_upwards [capped_budget hq, eventually_ge_atTop (1:ℕ)] with N hN hpos
    have Npos : (0:ℝ) < N := by exact_mod_cast hpos
    have hN' : (⌈12*q (N^4950)⌉₊:ℝ) ≤ 12*(N:ℝ)^4950*N := by exact_mod_cast hN
    calc
      _ ≤ (12*(N:ℝ)^4950*N) * (C / ((N:ℝ)^4950*N^2)) :=
        mul_le_mul_of_nonneg_right hN' (by positivity)
      _ = (12*C)*(1/(N:ℝ)) := by field_simp

private theorem concentration_argument : Tendsto (fun N : ℕ => (N:ℝ)^198) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
  exact le_self_pow₀ (by exact_mod_cast hN) (by decide : 198 ≠ 0)

theorem density_tendsto :
    Tendsto (fun N : ℕ => (N:ℝ)^4950 * Real.exp (-(N:ℝ)^198 / 2)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 25 (1/2) (by norm_num)).comp
    concentration_argument
  apply h.congr
  intro N
  simp only [Function.comp_apply]
  rw [show (25:ℝ) = (25:ℕ) by norm_num, Real.rpow_natCast, ← pow_mul]
  congr 2
  ring

theorem mass_tendsto (C : ℝ) :
    Tendsto (fun N : ℕ => C / (N:ℝ)^198) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using
    (tendsto_inv_atTop_zero.comp concentration_argument).const_mul C

theorem small_errors {q : ℕ → ℝ} (hq : NearModel.NearLinear q) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (⌈12*q (N^4950)⌉₊:ℝ) * (201 / ((N:ℝ)^4950*N^2)) < ε ∧
      (N:ℝ)^4950 * Real.exp (-(N:ℝ)^198/2) < ε ∧
      (20000/99:ℝ) / (N:ℝ)^198 < ε := by
  filter_upwards [(collision_tendsto hq 201 (by norm_num)).eventually_lt_const he,
    density_tendsto.eventually_lt_const he, (mass_tendsto (20000/99)).eventually_lt_const he]
    with N hc hd hm
  exact ⟨hc,hd,hm⟩

#print axioms small_errors
end Paper01.PairScaleLimit
