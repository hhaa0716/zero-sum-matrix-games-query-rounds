import J5Finite

namespace Matched.Center
open Finset Real Posterior
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι]

/-- Sample independent row biases from a common law and common column marks, then conditional bits. -/
def sepBoard (n : ℕ) (b : ι → ℝ) (ν : Law ι) (θ : ℝ) : Law (Board n) :=
  (Law.joint (fun _ : Fin n => ν)).mix fun z =>
    (marks n θ).mix (bits θ (b ∘ z))

theorem sepBoard_eq (n : ℕ) (b : ι → ℝ) (ν : Law ι) (θ : ℝ) (f : Board n → ℝ) :
    (sepBoard n b ν θ).E f =
      (Law.joint (fun _ : Fin n => ν)).E (fun z => pay θ (b ∘ z) f) := by
  simp only [sepBoard,pay,Law.average]

end
end Matched.Center
