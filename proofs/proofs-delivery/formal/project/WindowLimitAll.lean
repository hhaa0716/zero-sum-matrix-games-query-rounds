import WholeWindow
import WindowLimit

/-! Right-hand limits for the least admissible batch caps of paper 01. -/
namespace BinaryReduction.WholeWindow

open Filter
open scoped Topology

/-- For either input class and any of the three tasks, the leading coefficient
of the least admissible, dimension-independent batch count is two. -/
theorem optimal_coefficient_two (D : InputClass) (t : Task) :
    Tendsto (fun s : ℝ => s * (optimal D t s : ℝ)) (𝓝[>] 0) (𝓝 2) :=
  WindowLimit.coefficient_two (optimal D t) (five_batch_window D t)

/-- The limit statement for a specified input class and output requirement. -/
abbrev LeadingTwo (D : InputClass) (t : Task) : Prop :=
  Tendsto (fun s : ℝ => s * (optimal D t s : ℝ)) (𝓝[>] 0) (𝓝 2)

/-- Enumeration of the six statements in the manuscript's corollary. -/
theorem six_coefficients :
    LeadingTwo .rational .value ∧ LeadingTwo .rational .gap ∧ LeadingTwo .rational .both ∧
    LeadingTwo .binary .value ∧ LeadingTwo .binary .gap ∧ LeadingTwo .binary .both :=
  ⟨optimal_coefficient_two .rational .value, optimal_coefficient_two .rational .gap,
   optimal_coefficient_two .rational .both, optimal_coefficient_two .binary .value,
   optimal_coefficient_two .binary .gap, optimal_coefficient_two .binary .both⟩

end BinaryReduction.WholeWindow
