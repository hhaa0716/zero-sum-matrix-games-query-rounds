import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integer draw budgets sufficient for the row and column covering
lemmas in §2 and the two simultaneous empirical estimates in §3. -/

namespace Paper01.DrawCounts

/-- Offline size of a single empirical test (this does not itself read any entries). -/
noncomputable def netSize (n : ℕ) (δ : ℝ) : ℕ :=
  ⌈128 * (δ⁻¹)^2 * Real.log (4*(n:ℝ))⌉₊

noncomputable def columnDraws (n k : ℕ) (D δ ξ : ℝ) : ℕ :=
  ⌈(4*D/δ) * ((k:ℝ)*Real.log (2*(n:ℝ)+1) + Real.log (n:ℝ) - Real.log ξ)⌉₊

noncomputable def rowDraws (n k : ℕ) (η ξ : ℝ) : ℕ :=
  ⌈((k:ℝ)*Real.log (n:ℝ) - Real.log ξ)/η⌉₊

noncomputable def empiricalDraws (n : ℕ) (δ ξ : ℝ) : ℕ :=
  ⌈(δ⁻¹)^2 * (Real.log (2*(n:ℝ)) - Real.log ξ)⌉₊

private theorem logFour_pos {n : ℕ} (hn : 0 < n) : 0 < Real.log (4*(n:ℝ)) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact Real.log_pos (by linarith)

theorem netSize_pos {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    0 < netSize n δ := by
  apply Nat.ceil_pos.mpr
  have := logFour_pos hn
  positivity

/-- The same net size covers signed dual tests of width two at tolerance
δ/8, and row tests of width one at tolerance δ/2. -/
theorem net_budgets {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    4 * Real.log (4*(n:ℝ)) ≤ 2*(netSize n δ:ℝ)*(δ/8)^2 ∧
    Real.log (4*(n:ℝ)) ≤ 2*(netSize n δ:ℝ)*(δ/2)^2 := by
  have h : 128 * Real.log (4*(n:ℝ)) ≤ (netSize n δ:ℝ)*δ^2 := by
    calc
      _ = (128*(δ⁻¹)^2*Real.log (4*(n:ℝ))) * δ^2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (sq_nonneg _)
  have hl := logFour_pos hn
  constructor <;> linarith

theorem column_budget {n k : ℕ} {D δ ξ : ℝ} (hD : 0 < D) (hδ : 0 < δ) :
    (k:ℝ)*Real.log (2*(n:ℝ)+1) + Real.log (n:ℝ) - Real.log ξ ≤
      (columnDraws n k D δ ξ:ℝ) * (δ/(4*D)) := by
  let L := (k:ℝ)*Real.log (2*(n:ℝ)+1) + Real.log (n:ℝ) - Real.log ξ
  change L ≤ _
  calc
    L = ((4*D/δ)*L) * (δ/(4*D)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)

/-- Exact entropy of all ordered empirical signed tests with a threshold
chosen at one of the n actual column scores. -/
theorem column_family_budget {n k : ℕ} (hn : 0 < n) {D δ ξ : ℝ}
    (hD : 0 < D) (hδ : 0 < δ) :
    Real.log ((2*(n:ℝ)+1)^k * n) - Real.log ξ ≤
      (columnDraws n k D δ ξ:ℝ) * (δ/(4*D)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [Real.log_mul (by positivity) hn'.ne', Real.log_pow]
  exact column_budget hD hδ

theorem row_budget {n k : ℕ} {η ξ : ℝ} (hη : 0 < η) :
    (k:ℝ)*Real.log (n:ℝ) - Real.log ξ ≤ (rowDraws n k η ξ:ℝ) * η := by
  apply (div_le_iff₀ hη).1
  exact Nat.le_ceil _

theorem empirical_budget {n : ℕ} (hn : 0 < n) {δ ξ : ℝ} (hδ : 0 < δ) (hξ : 0 < ξ) :
    Real.log (2*(n:ℝ)/ξ) ≤ 2*(empiricalDraws n δ ξ:ℝ)*δ^2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [Real.log_div (by positivity) hξ.ne']
  let L := Real.log (2*(n:ℝ)) - Real.log ξ
  have h : L ≤ (empiricalDraws n δ ξ:ℝ)*δ^2 := by
    calc
      _ = (δ⁻¹ ^2*L) * δ^2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (sq_nonneg _)
  change L ≤ _
  nlinarith [mul_nonneg (Nat.cast_nonneg (empiricalDraws n δ ξ) : (0:ℝ) ≤ _) (sq_nonneg δ)]

theorem positive_draws {n k : ℕ} (hn : 0 < n) {D δ η ξ : ℝ}
    (hD : 0 < D) (hδ : 0 < δ) (hη : 0 < η) (hξ : 0 < ξ) (hξ' : ξ < 1) :
    0 < columnDraws n k D δ ξ ∧ 0 < rowDraws n k η ξ ∧ 0 < empiricalDraws n δ ξ := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hnlog := Real.log_nonneg hn'
  have hl := Real.log_nonneg (show 1 ≤ 2*(n:ℝ)+1 by linarith)
  have hl' := Real.log_nonneg (show 1 ≤ 2*(n:ℝ) by linarith)
  have hξlog := Real.log_neg hξ hξ'
  have hkc : 0 ≤ (k:ℝ)*Real.log (2*(n:ℝ)+1) := by positivity
  have hkr : 0 ≤ (k:ℝ)*Real.log (n:ℝ) := by positivity
  refine ⟨Nat.ceil_pos.mpr ?_, Nat.ceil_pos.mpr ?_, Nat.ceil_pos.mpr ?_⟩
  · exact mul_pos (by positivity) (by linarith)
  · exact div_pos (by linarith) hη
  · exact mul_pos (by positivity) (by linarith)

#print axioms net_budgets
#print axioms column_family_budget
#print axioms row_budget
#print axioms empirical_budget

end Paper01.DrawCounts
