import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The finite one-batch strategy inequalities imply the leading expected-cost
coefficient, for fixed precision below one as well as for precision tending to zero. -/
namespace Paper01.ExtensionCheck.RectStrategyLimit
open Filter
open scoped Topology

/-- Divide out the rectangular table size and bound the rounding correction
uniformly over all tolerances at most a fixed s₀ < 1. -/
theorem normalized_lower {m n : ℕ} {s s₀ p q : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hs : s ≤ s₀) (hs₀ : s₀ < 1)
    (lower : p * ((m:ℝ) * n) ≤ m * (⌊1/(1-s)⌋₊:ℝ) + q) :
    p - (1/(1-s₀))/(n:ℝ) ≤ q / ((m:ℝ)*n) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have d : 0 < 1-s := by linarith
  have hc : (⌊1/(1-s)⌋₊:ℝ) ≤ 1/(1-s₀) :=
    (Nat.floor_le (by positivity)).trans (one_div_le_one_div_of_le (by linarith) (by linarith))
  apply (le_div_iff₀ (mul_pos hm' hn')).2
  have cancel : (p - (1/(1-s₀))/(n:ℝ))*((m:ℝ)*n)
      = p*((m:ℝ)*n) - m*(1/(1-s₀)) := by field_simp
  rw [cancel]
  linarith [mul_le_mul_of_nonneg_left hc hm'.le]

/-- The cost set need not contain a minimizer. Membership of the probabilistic
full-read benchmark supplies the upper bound on the infimum. -/
theorem optimal_limit (m n : ℕ → ℕ) (s : ℕ → ℝ) (p s₀ : ℝ) (cost : ℕ → Set ℝ)
    (hm : ∀ᶠ t in atTop, 0 < m t) (hn : Tendsto n atTop atTop)
    (hs : ∀ᶠ t in atTop, s t ≤ s₀) (hs₀ : s₀ < 1)
    (lower : ∀ᶠ t in atTop, ∀ q ∈ cost t,
      p * ((m t:ℝ)*n t) ≤ m t * (⌊1/(1-s t)⌋₊:ℝ) + q)
    (upper : ∀ᶠ t in atTop, p * ((m t:ℝ)*n t) ∈ cost t) :
    Tendsto (fun t => sInf (cost t) / ((m t:ℝ)*n t)) atTop (𝓝 p) := by
  have small : Tendsto (fun t => (1/(1-s₀))/(n t:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hn)
  have lo : Tendsto (fun t => p - (1/(1-s₀))/(n t:ℝ)) atTop (𝓝 p) := by
    simpa using small.const_sub p
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds
  · filter_upwards [hm, hn.eventually_gt_atTop 0, hs, lower, upper] with t hm' hn' hs' hq hu
    have pos : 0 < ((m t:ℝ)*n t) := mul_pos (by exact_mod_cast hm') (by exact_mod_cast hn')
    apply (le_div_iff₀ pos).2
    apply le_csInf ⟨_, hu⟩
    intro q hmem
    exact (le_div_iff₀ pos).1 (normalized_lower hm' hn' hs' hs₀ (hq q hmem))
  · filter_upwards [hm, hn.eventually_gt_atTop 0, lower, upper] with t hm' hn' hq hu
    have pos : 0 < ((m t:ℝ)*n t) := mul_pos (by exact_mod_cast hm') (by exact_mod_cast hn')
    apply (div_le_iff₀ pos).2
    apply csInf_le _ hu
    refine ⟨p * ((m t:ℝ)*n t) - m t * (⌊1/(1-s t)⌋₊:ℝ), ?_⟩
    intro q hmem
    linarith [hq q hmem]

theorem vanishing (m n : ℕ → ℕ) (s : ℕ → ℝ) (p : ℝ) (cost : ℕ → Set ℝ)
    (hm : ∀ᶠ t in atTop, 0 < m t) (hn : Tendsto n atTop atTop)
    (hs : Tendsto s atTop (𝓝 0))
    (lower : ∀ᶠ t in atTop, ∀ q ∈ cost t,
      p * ((m t:ℝ)*n t) ≤ m t * (⌊1/(1-s t)⌋₊:ℝ) + q)
    (upper : ∀ᶠ t in atTop, p * ((m t:ℝ)*n t) ∈ cost t) :
    Tendsto (fun t => sInf (cost t) / ((m t:ℝ)*n t)) atTop (𝓝 p) :=
  optimal_limit m n s p (1/2) cost hm hn
    ((hs.eventually_lt_const (by norm_num : (0:ℝ)<1/2)).mono (fun _ h => h.le))
    (by norm_num) lower upper

theorem fixed (m n : ℕ → ℕ) (s p : ℝ) (cost : ℕ → Set ℝ)
    (hm : ∀ᶠ t in atTop, 0 < m t) (hn : Tendsto n atTop atTop) (hs : s < 1)
    (lower : ∀ᶠ t in atTop, ∀ q ∈ cost t,
      p * ((m t:ℝ)*n t) ≤ m t * (⌊1/(1-s)⌋₊:ℝ) + q)
    (upper : ∀ᶠ t in atTop, p * ((m t:ℝ)*n t) ∈ cost t) :
    Tendsto (fun t => sInf (cost t) / ((m t:ℝ)*n t)) atTop (𝓝 p) :=
  optimal_limit m n (fun _ => s) p s cost hm hn (Eventually.of_forall fun _ => le_rfl)
    hs lower upper

#print axioms vanishing
#print axioms fixed
#print axioms optimal_limit
end Paper01.ExtensionCheck.RectStrategyLimit

