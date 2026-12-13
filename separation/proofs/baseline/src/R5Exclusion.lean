import R5LogPrices
import C5Stop

namespace RoundBudget
open Real MeasureTheory Paper01 Paper01.FirstReadNormalForm BinaryReduction.WholeWindow
open scoped Classical
noncomputable section
variable {n R h L m : ℕ} {s p q a : ℝ} {D : InputClass} {task : Task}
open Paper01.Adaptive Paper01.PathCollision Paper01.ValueQueryModel Filter
variable {Q C : ℝ}

open Edge2.Coarse.Stair (logN diverges)
variable {j : ℕ} {s₀ c : ℝ}


/-- Even an unbounded but eventually stable procedure cannot recover
the column strategy at the iterated-log value budget. -/
theorem no_column (hj : 3≤j) (h0 : 0<s₀) (h1 : s₀<1/2) (hC : 1≤C) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ s : ℝ, 2*log (log n)/log n ≤ s → s ≤ s₀ →
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
    ¬(RangeProof.HaltingColumn n μ s (n*lowPrice C j n s) ∨
      RangeProof.Finds n μ s (n*lowPrice C j n s)) := by
  obtain ⟨c,hc,g⟩ := RangeProof.strategy_lower h0 h1
  filter_upwards [g,ready_event,logs_separate hj hc hC] with n lower r h
  intro _ s hs hs2 Ω _ μ _ a
  have np : 0<(n:ℝ) := by linarith [r.2.1]
  have sp := (base_conditions (by linarith [r.1] : 1200 ≤ log (n:ℝ)) hs).1
  have b := lower s sp hs2 μ a
  have k : c*(RangeProof.F n s / n) ≤ lowPrice C j n s := by
    rw [←mul_div_assoc,div_le_iff₀ np]
    linarith only [b]
  have e := (mul_le_mul_of_nonneg_left (logsF r hs (hs2.trans_lt h1)).1 hc.le).trans k
  unfold lowPrice at e
  linarith only [e,mul_lt_mul_of_pos_right h (by positivity : 0<1/s^2)]

theorem no_strategies (hj : 3≤j) (h0 : 0<s₀) (h1 : s₀<1/2) (hC : 1≤C) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ (D : InputClass) (s : ℝ),
    2*log (log n)/log n ≤ s → s ≤ s₀ →
    ¬Complexity.Admissible n D .gap s (n*lowPrice C j n s) ∧
    ¬Complexity.Admissible n D .both s (n*lowPrice C j n s) := by
  filter_upwards [no_column.{0} hj h0 h1 hC] with n f
  intro _ D s hs hs2
  constructor <;> intro a
  · obtain ⟨Ω,m,μ,p,h⟩ := Complexity.toColumn a (Or.inl rfl)
    let := m
    let := p
    exact f s hs hs2 μ h
  obtain ⟨Ω,m,μ,p,h⟩ := Complexity.toColumn a (Or.inr rfl)
  let := m
  let := p
  exact f s hs hs2 μ h

#print axioms no_column
#print axioms no_strategies

end
end RoundBudget

