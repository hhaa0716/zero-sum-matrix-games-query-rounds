import NearWeak
import NearStrong

/-! The two binary boards in section 10 have disjoint intervals of valid
value estimates whenever the permitted error is below half their gap. -/

namespace Paper01.NearBoards

open HiddenPath Paper01.Upper

variable {n r : ℕ} {t : ℕ → ℕ} [NeZero n]

theorem separated (h : Thresholds n r t) (row col : Equiv.Perm (Fin n)) (ε z : ℝ)
    (split : 2*ε < 1/(r:ℝ)) :
    NearModel.Good (board r t row col false) ε .value z →
      ¬NearModel.Good (board r t row col true) ε .value z := by
  intro weak strong
  change |z-IntervalSolver.gameValue (fun i j => (board r t row col false i j:ℝ))| ≤ ε at weak
  change |z-IntervalSolver.gameValue (fun i j => (board r t row col true i j:ℝ))| ≤ ε at strong
  rw [OutputMatch.certified_value (weak_value h row col)] at weak
  rw [OutputMatch.certified_value (strong_value h row col)] at strong
  push_cast at weak strong
  linarith [(abs_le.mp weak).2,(abs_le.mp strong).1]

#print axioms separated
end Paper01.NearBoards
