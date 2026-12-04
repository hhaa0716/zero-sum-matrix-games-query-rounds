import DenseTransfer

namespace Paper01.FrontCover
open Finset
open scoped Classical

variable {J : Type*} [Fintype J]

/-- Strategy mass lying outside the indicated sample pool. -/
noncomputable def outside (w : J → ℝ) (S : Set J) : ℝ :=
  ∑ j ∈ univ.filter (fun j => j ∉ S), w j

/-- Mass clipped when a strategy is truncated at a coordinatewise cap. -/
noncomputable def tailMass (q cap : J → ℝ) : ℝ :=
  ∑ j, max (q j - cap j) 0

end Paper01.FrontCover
