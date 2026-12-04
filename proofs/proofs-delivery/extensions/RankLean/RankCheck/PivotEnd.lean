import RankCheck.PivotMinimax
import RankCheck.PivotResources

namespace RankCheck.PivotAlgorithm
open Matrix
variable {U V : Type} [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]

/-- The fixed query plan needs only the public dimension and rank promise. -/
noncomputable def queryPlan (r : ℕ) : Plan (U × V) (Output U V) :=
  build sparseSolver r 0 Fin.elim0 Fin.elim0 0

/-- End-to-end on a masked finite-address batch oracle. This covers every
real input of rank at most r, with no payoff normalization requirement. -/
theorem joint_all (r : ℕ) (A : Matrix U V ℝ) (hr : A.rank ≤ r) :
    let e := execute (fun a : U × V => A a.1 a.2) (queryPlan r)
    Correct A e.output ∧ e.rounds ≤ 2*r ∧
      e.cost ≤ r*((Fintype.card U + Fintype.card V)*(r+2)) := by
  dsimp only
  constructor
  · apply build_correct
    · rw [(Pivot.empty_start A).1]
      exact one_ne_zero
    · intro p
      exact Fin.elim0 p
    · intro i p
      exact Fin.elim0 p
    · simpa using hr
  · simpa [queryPlan] using build_resources sparseSolver (fun a : U × V => A a.1 a.2) r 0
      Fin.elim0 Fin.elim0 0

end RankCheck.PivotAlgorithm
