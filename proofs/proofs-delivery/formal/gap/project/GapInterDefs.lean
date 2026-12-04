import DiagParams

namespace Paper01.GapInterCost
open BinaryReduction
noncomputable section

def pilot (n : ℕ) : ℝ := 1 / (DiagParams.L n) ^ (3/4 : ℝ)
def mesh (n : ℕ) : ℕ := ⌈2 * pilot n / DiagParams.s n⌉₊
def finePaid (n : ℕ) : ℕ :=
  FrontTwoBatch.budget n (mesh n + 1) (DiagParams.d n) (DiagParams.l n)
    (DiagParams.k n) (DiagParams.steps n)
def paid (n : ℕ) : ℕ := CrossParameters.Q n (pilot n) + finePaid n
def rounds (n : ℕ) : ℕ := CrossParameters.rounds (pilot n) + 2 * DiagParams.steps n

end
end Paper01.GapInterCost
