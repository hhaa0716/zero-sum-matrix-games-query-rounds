import R5Join
import Q5Cycle

namespace RoundBudget
open Real MeasureTheory Paper01 Paper01.FirstReadNormalForm BinaryReduction.WholeWindow
open scoped Classical
noncomputable section
variable {n R h L m : ℕ} {s p q a : ℝ} {D : InputClass} {task : Task}
open Paper01.Adaptive Paper01.PathCollision Paper01.ValueQueryModel Filter
variable {Q C : ℝ}

theorem theoremC : ∃ C : ℝ, 1 ≤ C ∧ productSpec C :=
  combineC (estimate_close Review.pilotC)

#print axioms theoremC

end
end RoundBudget

