import DiagCoarseCost
import DiagParameter
import DiagProduct
import DiagActualDraws
import DiagSpeed
import Mathlib.Tactic

/-! Complexity of the actual two-phase deterministic horizons and hard caps. -/
namespace Paper01.DiagTotals
open Filter DiagParams
noncomputable section

theorem rounds_bound : ∀ᶠ n : ℕ in atTop, (rounds n : ℝ) ≤
    2807 * (Real.log n / Real.sqrt (Real.log (Real.log n))) := by
  filter_upwards [eventually_ge_atTop 4, DiagParameter.bounds] with n hn h
  obtain ⟨_, hcoarse⟩ := DiagCoarseCost.bounds hn h.large h.big
  have hsum := add_le_add hcoarse (mul_le_mul_of_nonneg_left h.iter (show 0≤(2:ℝ) by norm_num))
  unfold rounds
  push_cast
  calc
    _ ≤ _ := hsum
    _ = _ := by unfold L; ring

theorem paid_bound : ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
    (paid n : ℝ) ≤ C * (n:ℝ) * (Real.log n)^7 := by
  obtain ⟨C,hC,hd⟩ := DiagActualDraws.eventual
  refine ⟨120000+5*C^4, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 4, DiagParameter.bounds,
    DiagProduct.log_absorb, hd] with n hn h hl hd'
  have hn1 : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  have hc := (DiagCoarseCost.bounds hn h.large h.big).1
  have hg : ((intervals n + 1 : ℕ) : ℝ) ≤ C*Real.sqrt (L n) := by
    push_cast
    exact h.mesh.trans (by gcongr; linarith)
  have ht : (steps n : ℝ) ≤ C*L n :=
    h.steps_lin.trans (mul_le_mul_of_nonneg_right hC (by linarith [h.large]))
  have hf := DiagProduct.cost hn1 h.large (by linarith : (1:ℝ)≤C) hl ht hg hd'.1 hd'.2.1 hd'.2.2
  unfold paid
  push_cast
  calc
    _ ≤ _ := add_le_add hc hf
    _ = _ := by unfold L; ring

/-- In particular, the certified horizon is strictly below every positive
constant multiple of log n on all sufficiently large dimensions. -/
theorem rounds_sublog (c : ℝ) (hc : 0<c) : ∀ᶠ n : ℕ in atTop,
    (rounds n : ℝ) < c * Real.log n :=
  DiagSpeed.little_o rounds 2807 rounds_bound c hc

#print axioms paid_bound
#print axioms rounds_bound
#print axioms rounds_sublog
end
end Paper01.DiagTotals
