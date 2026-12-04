import TightActualBinary
import TightTails
import TightFullTable
import TightBudgetLower
import TightValueBounds

/-! Two-sided bounds under the classical payoff-query allowance. The upper
and lower batch bounds differ by a square root of a doubly logarithmic
factor. The uniform upper uses one dimension threshold for all accuracies. -/
namespace Paper01.TightValueMain
open Filter MeasureTheory
open TightActualBinary
noncomputable section

abbrev existsRun (n : ℕ) (s : ℝ) (R Q : ℕ) : Prop :=
  ∀ [NeZero n], Available n s R Q

theorem uniform :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, 0 < s → s ≤ 1 →
      ∃ R Q : ℕ, existsRun n s R Q ∧ (R:ℝ) ≤ 2050/s ∧
        (Q:ℝ) ≤ min ((n:ℝ)^2) (6150*n*Real.log n/s^2) := by
  apply TightValueBounds.assemble existsRun
  · intro n _ s hs _
    exact ⟨Unit, inferInstance, Measure.dirac (), inferInstance, TightFullTable.exact_value _ _ _ hs⟩
  · intro n hn hx s hs hs1 _
    obtain ⟨hk,hB,_,_,horizon⟩ := TightGeneralParams.finite hn hx hs hs1
    obtain ⟨hd,tail⟩ := TightGeometric.tail_actual hn hx hs hs1
    exact TightActualBinary.finite n s (s/8) hs hs1 rfl
      (TightGeneralParams.blocks s) (TightGeneralParams.width n s)
      (TightGeneralParams.draws n s) hB hk hd horizon tail

/-- A dimension-dependent accuracy, with the classical seven-log budget
replaced by three logs. The two resources are pathwise bounds. -/
theorem inverse_log :
    ∀ᶠ n : ℕ in atTop, ∃ R Q : ℕ, existsRun n (1 / Real.log n) R Q ∧
      (R:ℝ) ≤ 2050*Real.log n ∧
      (Q:ℝ) ≤ min ((n:ℝ)^2) (6150*n*(Real.log n)^3) := by
  have lim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [uniform, lim.eventually_ge_atTop (1:ℝ)] with n alg hx
  change 1 ≤ Real.log (n:ℝ) at hx
  have hpos : 0 < Real.log (n:ℝ) := by linarith
  have hs : 1/Real.log (n:ℝ) ≤ 1 := (div_le_iff₀ hpos).2 (by linarith)
  obtain ⟨R,Q,h,hr,hq⟩ := alg _ (one_div_pos.mpr hpos) hs
  have e : 6150*(n:ℝ)*Real.log n/(1/Real.log n)^2 =
      6150*n*(Real.log n)^3 := by
    calc
      _ = (6150*(n:ℝ)*Real.log n)*(Real.log n)^2 := by
        rw [div_pow, one_pow, div_div_eq_mul_div, div_one]
      _ = _ := by ring
  rw [e] at hq
  exact ⟨R,Q,h,by simpa using hr,hq⟩

/-- The explicit shortcut used in the detailed inverse-log calculation. -/
theorem explicit_curve {n : ℕ} [NeZero n] (hn : 24 ≤ n) (hx : 1 ≤ TightParams.x n) :
    Available n (TightParams.s n) (TightParams.rounds n) (TightParams.paid n) := by
  obtain ⟨hs,hs1,hk,hB,_,_,horizon⟩ := TightParams.finite hn hx
  obtain ⟨hd,tail⟩ := TightGeometric.tail_direct hn hx
  exact TightActualBinary.finite n _ _ hs hs1 rfl _ _ _ hB hk hd horizon tail

#print axioms uniform
#print axioms inverse_log
#print axioms explicit_curve
#print axioms TightBudgetLower.classical_budget
end
end Paper01.TightValueMain
