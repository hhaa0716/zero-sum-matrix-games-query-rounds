import CurveHighUpperModel
import CurveTierUniform
import CurveBudgetStitch

/-! A common dimension threshold and a common cap on batches work throughout
the continuous budget interval. Rules for all tasks have a deterministic
bill on every path, including runs with an unsuccessful report. -/
namespace Paper01.CurveAllUpper
open Filter BinaryReduction.WholeWindow
noncomputable section

theorem upper :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ n : ℕ in atTop, ∀ f : ℝ,
      4*Real.log (Real.log n) ≤ f → f ≤ Real.log n →
      ∃ R Q : ℕ, (∀ [NeZero n] (D : InputClass) (t : Task),
        CurveHighUpperModel.Available n D t (1/Real.log n) R Q) ∧
        (R:ℝ) ≤ K*(Real.log n/Real.sqrt f) ∧ (Q:ℝ) ≤ n*Real.exp f := by
  let P (n R Q : ℕ) := ∀ [NeZero n] (D : InputClass) (t : Task),
    CurveHighUpperModel.Available n D t (1/Real.log n) R Q
  obtain ⟨C,L,hC,hL,base⟩ := CurveTierUniform.upper (1/2) (by norm_num)
  have fixed : ∀ᶠ n : ℕ in atTop, ∃ R Q : ℕ, P n R Q ∧
      (R:ℝ) ≤ L*(Real.log n/Real.sqrt (Real.log (Real.log n))) ∧
      (Q:ℝ) ≤ C*n*(Real.log n)^(7/2:ℝ) := by
    filter_upwards [base,eventually_ge_atTop (1:ℕ)] with n h hn
    let : NeZero n := ⟨by omega⟩
    obtain ⟨R,Q,run,rounds,bill⟩ := h
    rw [show (3:ℝ)+1/2=7/2 by norm_num] at bill
    exact ⟨R,Q,fun [NeZero n] D t => run D t,rounds,bill⟩
  have high : ∀ᶠ n : ℕ in atTop, ∀ f : ℝ, 128*Real.log (Real.log n) ≤ f →
      f ≤ Real.log n → ∃ R Q : ℕ, P n R Q ∧
        (R:ℝ) ≤ 1548*(Real.log n/Real.sqrt f) ∧ (Q:ℝ) ≤ n*Real.exp f := by
    filter_upwards [CurveHighUpperModel.upper,eventually_ge_atTop (1:ℕ)] with n alg hn
    let : NeZero n := ⟨by omega⟩
    intro f hf hx
    obtain ⟨R,Q,run,rounds,cost⟩ := alg f hf hx
    exact ⟨R,Q,fun [NeZero n] D t => run D t,rounds,cost⟩
  exact CurveBudgetStitch.upper_curve hC hL.le fixed high

#print axioms upper
end
end Paper01.CurveAllUpper
