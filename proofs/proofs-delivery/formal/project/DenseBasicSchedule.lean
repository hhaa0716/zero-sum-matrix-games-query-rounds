import DenseBasicCost
import DenseBasicAsymptotic
import StageBudget
import DyadicParameters

/-! Predetermined integer query and batch allowances for the basic
general-matrix algorithm (§4). The finite sum is evaluated at fixed target
accuracy; all dependence of its entry constant on that accuracy is allowed. -/

namespace Paper01.Upper.DenseBasicSchedule
open Finset Filter Paper01.DrawCounts StageBudget DenseBasicCost
noncomputable section

def delta (j : ℕ) : ℝ := tolerance j / 16
def steps (j : ℕ) : ℕ := ⌈Real.sqrt (64 / tolerance j)⌉₊

/-- Initial pre-read, then clipping columns, empirical dual rows and
payoff columns, and at most K marked rows per inner step. -/
def lineSlots (n : ℕ) (ξ : ℝ) (j : ℕ) : ℕ :=
  let δ := delta j
  let K := preRows n δ ξ
  let cols := columnDraws n (netSize n δ) ((2:ℝ)^clippingExponent n (1/4)) δ ξ
  let emp := empiricalDraws n δ ξ
  K + steps j * (cols + 2*(emp+1) + K)

def entrySlots (n : ℕ) (ξ : ℝ) (j : ℕ) : ℕ := n * lineSlots n ξ j
def queries (s : ℝ) (hs : 0 < s) (n : ℕ) (ξ : ℝ) : ℕ :=
  ∑ j ∈ range (stages s hs), entrySlots n ξ j
def batches (s : ℝ) (hs : 0 < s) : ℕ :=
  ∑ j ∈ range (stages s hs), (1+3*steps j)

theorem delta_pos (j : ℕ) : 0 < delta j :=
  div_pos (div_pos (width_pos j) (by norm_num)) (by norm_num)

theorem lineSlots_order (ξ : ℝ) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (lineSlots n ξ j : ℝ) ≤ C * (Real.sqrt n * Real.log (2*(n:ℝ))) := by
  have hd := delta_pos j
  obtain ⟨C, hC, eventual⟩ := DenseCounts.basic_sample_counts (ξ := ξ) hd
  let P := 32*((delta j)⁻¹+2*Real.sqrt (Real.log (2/ξ)))+2
  have hP : 0 < P := by unfold P; positivity
  refine ⟨P + (steps j:ℝ)*(3*C+2+P), by positivity, ?_⟩
  have diverges := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventual, eventually_ge_atTop (1:ℕ), diverges.eventually_ge_atTop 1]
    with n hn hn1 hlog
  obtain ⟨col, emp⟩ := hn
  have nk : 0 < n := by omega
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have np : 0 < (n:ℝ) := by linarith
  have pres : (preRows n (delta j) ξ : ℝ) ≤ P*(Real.sqrt n * Real.log (2*(n:ℝ))) :=
    preRows_le nk hd
  let W := Real.sqrt n * Real.log (2*(n:ℝ))
  have hlogn : 1 ≤ Real.log (n:ℝ) := hlog
  have hlog2 : 1 ≤ Real.log (2*(n:ℝ)) := hlogn.trans (Real.log_le_log np (by linarith))
  have ws : 1 ≤ W := one_le_mul_of_one_le_of_one_le (by simpa using Real.sqrt_le_sqrt hnr) hlog2
  let Q := columnDraws n (netSize n (delta j)) ((2:ℝ)^clippingExponent n (1/4)) (delta j) ξ
  let E := empiricalDraws n (delta j) ξ
  let K := preRows n (delta j) ξ
  change (Q:ℝ) ≤ C*W at col
  change (E:ℝ) ≤ C*W at emp
  change (K:ℝ) ≤ P*W at pres
  have sub : (Q:ℝ) + 2*((E:ℝ)+1) + K ≤ (3*C+2+P)*W := by
    linarith only [col,emp,pres,ws]
  change ((K + steps j * (Q + 2*(E+1)+K):ℕ):ℝ) ≤ _ * W
  push_cast
  linarith only [pres, mul_le_mul_of_nonneg_left sub (show 0 ≤ (steps j:ℝ) by positivity)]

theorem entrySlots_order (ξ : ℝ) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (entrySlots n ξ j : ℝ) ≤ C * ((n:ℝ)^(3/2:ℝ)*Real.log (2*(n:ℝ))) := by
  obtain ⟨C,hC,h⟩ := lineSlots_order ξ j
  refine ⟨C,hC,?_⟩
  filter_upwards [h, eventually_ge_atTop (1:ℕ)] with n hn hn1
  have np : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have combine : (n:ℝ) * Real.sqrt n = (n:ℝ)^(3/2:ℝ) := by
    rw [Real.sqrt_eq_rpow, show (3/2:ℝ) = 1+1/2 by ring, Real.rpow_add np, Real.rpow_one]
  unfold entrySlots
  rw [Nat.cast_mul, ← combine]
  linarith only [mul_le_mul_of_nonneg_left hn np.le]

private theorem prefix_order (ξ : ℝ) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ((∑ j ∈ range N, entrySlots n ξ j : ℕ) : ℝ) ≤
        C*((n:ℝ)^(3/2:ℝ)*Real.log (2*(n:ℝ))) := by
  induction N with
  | zero =>
    refine ⟨1, by norm_num, ?_⟩
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have hlog : 0 ≤ Real.log (2*(n:ℝ)) := Real.log_nonneg (by linarith)
    simpa only [range_zero, sum_empty, Nat.cast_zero, one_mul] using
      mul_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ (n:ℝ)) (3/2:ℝ)) hlog
  | succ N ih =>
    obtain ⟨C,hC,h⟩ := ih
    obtain ⟨B,hB,h'⟩ := entrySlots_order ξ N
    refine ⟨C+B, by linarith, ?_⟩
    filter_upwards [h,h'] with n hn hn'
    rw [sum_range_succ, Nat.cast_add, add_mul]
    exact add_le_add hn hn'

/-- For each fixed s and fixed per-event failure allowance, summing all
actual stage allowances gives O_s(n^{3/2} log(2n)) entry queries. -/
theorem queries_order (s : ℝ) (hs : 0 < s) (ξ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (queries s hs n ξ : ℝ) ≤ C*((n:ℝ)^(3/2:ℝ)*Real.log (2*(n:ℝ))) :=
  prefix_order ξ (stages s hs)

/-- The coefficient of s^{-1/2} is absolute, independently of the target
precision, dimension, and sampling allowance. -/
theorem batches_le (s : ℝ) (hs : 0 < s) (h1 : s < 1) :
    (batches s hs : ℝ) ≤
      (28 * (Real.sqrt (8/5) / (Real.sqrt (8/5)-1)) * Real.sqrt 8) / Real.sqrt s := by
  have h := rounded_batch_bound 1 3 (κ := 64) hs h1 (by norm_num)
  have h64 : Real.sqrt (64:ℝ) = 8 := by norm_num
  have coeff : (1:ℝ)+3*(Real.sqrt 64+1) = 28 := by rw [h64]; norm_num
  simpa only [batches, steps, trialBatches, Nat.cast_sum, Nat.cast_one, Nat.cast_ofNat,
    coeff] using h

#print axioms queries_order
#print axioms batches_le
end
end Paper01.Upper.DenseBasicSchedule
