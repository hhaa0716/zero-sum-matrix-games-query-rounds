import PairFinite
import PairScaleReady

/-! At one percent and with arbitrary private random tapes, the least
dimension-independent near-linear batch cap lies between 201 and 203 for
each output task. A cofinal sequence of square binary inputs suffices
because the upper algorithm must work at every positive dimension. -/
namespace BinaryReduction.PairEndToEnd

open Paper01 Paper01.NearModel CrossOptimal PairExpected
noncomputable section

private theorem heavy_eq (N : ℕ) : PairEnvelope.heavy N = PairScaleReady.mass N := by
  unfold PairEnvelope.heavy PairScaleReady.mass
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, one_mul]
  ring

/-- The dimension witnessing failure can depend on the budget but precedes
the choice of private probability space and randomized algorithm. -/
theorem excluded {R : ℕ} (hR : R ≤ 200) (q : ℕ → ℝ) (hq : NearLinear q) :
    Obstruction .value (1/200) R q ∧ Obstruction .gap (1/100) R q := by
  obtain ⟨N,hN,small⟩ := PairScaleReady.choose q hq
  apply PairEnvelope.transfer hN (PairFinite.certificates hN hR)
  simpa only [PairEnvelope.collision, PairEnvelope.density, PairScaleReady.density,
    heavy_eq] using small

/-- Exact native task types and precision. For each task, the upper bound
comes from the checked cross algorithm and the lower bound from the
finite paired terminal-board experiment at the algorithm's own budget. -/
theorem one_percent :
    (∃ r : ℕ, IsLeast {a | Admissible .value (1/200) a} r ∧ 201 ≤ r ∧ r ≤ 203) ∧
    (∃ r : ℕ, IsLeast {a | Admissible .gap (1/100) a} r ∧ 201 ≤ r ∧ r ≤ 203) := by
  apply least_window
  · exact fun _ hr q hq => (excluded hr q hq).1
  · exact fun _ hr q hq => (excluded hr q hq).2

#print axioms excluded
#print axioms one_percent
end
end BinaryReduction.PairEndToEnd
