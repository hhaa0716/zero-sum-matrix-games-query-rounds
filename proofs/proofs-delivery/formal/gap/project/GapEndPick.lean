import IntervalSolver

/-! Choose the tighter of two interval certificates using only the reported
endpoints. Both strategy pairs use the orientation of the original game. -/
namespace Paper01.GapEndPick
open Upper.IntervalSolver
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J]

def narrower (p q : State I J) : State I J := if width p ≤ width q then p else q

theorem valid {A : I → J → ℝ} {p q : State I J} (hp : sound A p) (hq : sound A q) :
    sound A (narrower p q) := by
  unfold narrower
  split <;> assumption

theorem size (p q : State I J) : width (narrower p q) = min (width p) (width q) := by
  by_cases h : width p ≤ width q
  · simp [narrower,h]
  · simp [narrower,h,min_eq_right (le_of_not_ge h)]

theorem guarantee [Nonempty I] [Nonempty J] {A : I → J → ℝ} {p q : State I J} {s : ℝ}
    (hp : sound A p) (hq : sound A q) (hit : width p ≤ s ∨ width q ≤ s) :
    let b := narrower p q
    fullGap A b.row b.col ≤ s ∧ |midpoint b-gameValue A| ≤ s/2 := by
  apply output_guarantee (valid hp hq)
  rw [size]
  exact min_le_iff.mpr hit

#print axioms guarantee
end
end Paper01.GapEndPick

