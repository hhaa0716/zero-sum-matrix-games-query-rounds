import SingleLog.PrivateTape
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A finite-tape maximal inequality for the actual rounded proposals.
The state may contain the entire observed history. The one-step estimate is
required only before the first crossing, on reachable states. -/
namespace Paper01.SingleLog.DriftBridgeReview
open PrivateTape Finset
open scoped BigOperators Classical
noncomputable section

variable {U S : Type*} [Fintype U] [Nonempty U]

/-- A strict crossing at any observed prefix, including the final update. -/
def crosses (step : ℕ → S → U → S) (W : S → ℝ) (B : ℝ) :
    (k : ℕ) → ℕ → S → Tape U k → Prop
  | 0, _, s, _ => B < W s
  | k+1, t, s, w => B < W s ∨ crosses step W B k (t+1) (step t s w.1) w.2

/-- The actual fraction of uniform full tapes on which a crossing occurs. -/
def frequency (step : ℕ → S → U → S) (W : S → ℝ) (B : ℝ)
    (k t : ℕ) (s : S) : ℝ :=
  uniform fun w : Tape U k => if crosses step W B k t s w then 1 else 0

private theorem mean_mono {V : Type*} [Fintype V] {f g : V → ℝ}
    (h : ∀ u, f u ≤ g u) : uniform f ≤ uniform g :=
  div_le_div_of_nonneg_right (sum_le_sum fun u _ => h u) (Nat.cast_nonneg _)

private theorem mean_mul_right {V : Type*} [Fintype V] (f : V → ℝ) (a : ℝ) :
    uniform (fun v => f v * a) = uniform f * a := by
  unfold uniform
  rw [← sum_mul]
  ring

private theorem mean_mul_left {V : Type*} [Fintype V] (a : ℝ) (f : V → ℝ) :
    uniform (fun v => a * f v) = a * uniform f := by
  unfold uniform
  rw [← mul_sum]
  ring

/-- Finite-horizon multiplicative-drift maximal inequality. No uniformity
over possible histories or ideal-path coupling is needed. -/
theorem finite_maximal (step : ℕ → S → U → S) (W : S → ℝ) {B c : ℝ}
    {M : ℕ} (good : ℕ → S → Prop) (hc : 1 ≤ c)
    (nonneg : ∀ t s, good t s → 0 ≤ W s)
    (closed : ∀ t < M, ∀ s, good t s → W s ≤ B → ∀ u, good (t+1) (step t s u))
    (drift : ∀ t < M, ∀ s, good t s → W s ≤ B →
      uniform (fun u => W (step t s u)) ≤ c * W s)
    (k t : ℕ) (s : S) (horizon : t+k ≤ M) (hs : good t s) :
    frequency step W B k t s * B ≤ c^k * W s := by
  have hc0 : 0 ≤ c := le_trans zero_le_one hc
  induction k generalizing t s with
  | zero =>
    by_cases hit : B < W s
    · simpa [frequency, crosses, hit, uniform_const] using hit.le
    · simpa [frequency, crosses, hit, uniform_const] using nonneg t s hs
  | succ k ih =>
    have ht : t < M := by omega
    by_cases hit : B < W s
    · have p : frequency step W B (k+1) t s = 1 := by
        simp [frequency, crosses, hit, uniform_const]
      rw [p, one_mul]
      exact hit.le.trans (le_mul_of_one_le_left (nonneg t s hs) (one_le_pow₀ hc))
    · have quiet : W s ≤ B := le_of_not_gt hit
      have split : frequency step W B (k+1) t s =
          uniform (fun u => frequency step W B k (t+1) (step t s u)) := by
        unfold frequency
        simp only [crosses, hit, false_or]
        exact uniform_prod (fun w : U × Tape U k =>
          if crosses step W B k (t+1) (step t s w.1) w.2 then 1 else 0)
      rw [split, ← mean_mul_right]
      calc
        _ ≤ uniform (fun u => c^k * W (step t s u)) :=
          mean_mono fun u => ih (t+1) (step t s u) (by omega) (closed t ht s hs quiet u)
        _ = c^k * uniform (fun u => W (step t s u)) := mean_mul_left _ _
        _ ≤ c^k * (c * W s) := mul_le_mul_of_nonneg_left (drift t ht s hs quiet) (pow_nonneg hc0 _)
        _ = _ := by rw [pow_succ]; ring

theorem power_le_two {x : ℝ} (M : ℕ) (hx : 0 ≤ x) (hMx : (M:ℝ)*x ≤ 1/2) :
    (1+x)^M ≤ 2 := by
  calc
    (1+x)^M ≤ (Real.exp x)^M :=
      pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) _
    _ = Real.exp ((M:ℝ) * x) := (Real.exp_nat_mul x M).symm
    _ ≤ Real.exp (Real.log 2) :=
      Real.exp_le_exp_of_le (by linarith [Real.log_two_gt_d9])
    _ = _ := Real.exp_log (by norm_num)

/-- The numerical threshold and the floor-ticket error use the same constants
as the manuscript. The antecedent on H is automatically met by its ceiling. -/
theorem paper_probability (step : ℕ → S → U → S) (W : S → ℝ)
    {M n H : ℕ} {E η : ℝ} (s : S) (good : ℕ → S → Prop)
    (hn : 0 < n) (hM : 0 < M) (hE : 0 < E) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hH : 64 * (M:ℝ) * (2*(n:ℝ))^3 * 2^M ≤ H)
    (init : W s = 2*E) (initialGood : good 0 s)
    (nonneg : ∀ t y, good t y → 0 ≤ W y)
    (closed : ∀ t < M, ∀ y, good t y → W y ≤ 32*E*(2*(n:ℝ))^3 →
      ∀ u, good (t+1) (step t y u))
    (drift : ∀ t < M, ∀ y, good t y → W y ≤ 32*E*(2*(n:ℝ))^3 →
      uniform (fun u => W (step t y u)) ≤ (1+η*((2:ℝ)^M/H))*W y) :
    frequency step W (32*E*(2*(n:ℝ))^3) M 0 s ≤ 1/(8*(2*(n:ℝ))^3) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hcube : (1:ℝ) ≤ (2*(n:ℝ))^3 := one_le_pow₀ (by linarith)
  have posH : (0:ℝ) < H := lt_of_lt_of_le (by positivity) hH
  have hbase : 2*((M:ℝ)*2^M) ≤ 64*(M:ℝ)*(2*(n:ℝ))^3*2^M := by
    have hmul := mul_le_mul_of_nonneg_right hcube (show 0 ≤ (M:ℝ)*2^M by positivity)
    nlinarith only [hmul, show 0 ≤ (M:ℝ)*2^M by positivity]
  have hfrac : (M:ℝ)*((2:ℝ)^M/H) ≤ 1/2 := by
    rw [← mul_div_assoc, div_le_iff₀ posH]
    linarith [hbase.trans hH]
  have hMη : (M:ℝ)*(η*((2:ℝ)^M/H)) ≤ 1/2 := by
    apply le_trans _ hfrac
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) hη1) (Nat.cast_nonneg _)
  have hx : 0 ≤ η*((2:ℝ)^M/H) := by positivity
  have h := finite_maximal step W good (by linarith : 1 ≤ 1+η*((2:ℝ)^M/H))
    nonneg closed drift M 0 s (by omega) initialGood
  rw [init] at h
  have upper := h.trans (mul_le_mul_of_nonneg_right (power_le_two M hx hMη) (by positivity))
  apply (le_div_iff₀ (by positivity)).2
  have scaled := (mul_le_mul_iff_right₀ (show 0 < 4*E by positivity)).mp
    (show (4*E) * (frequency step W (32*E*(2*(n:ℝ))^3) M 0 s * (8*(2*(n:ℝ))^3))
        ≤ (4*E)*1 from by linarith only [upper])
  exact scaled

#print axioms finite_maximal
#print axioms paper_probability
end
end Paper01.SingleLog.DriftBridgeReview
