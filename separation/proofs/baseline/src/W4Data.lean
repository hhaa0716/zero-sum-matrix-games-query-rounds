import Z3Play

namespace Thin
open Batch2 Real BinaryReduction.FrontTwoBatch Finset
open scoped Classical
noncomputable section
variable {n M : ℕ} [NeZero n] {s : ℝ} (P : Param n M s)

structure BlockParam {n M : ℕ} {s : ℝ} (P : Param n M s) where
  B : ℕ
  K : ℕ
  G : ℝ
  δ : ℝ
  bp : 0 < B
  g : G = exp (2*P.η*B)
  dl : 0 < δ
  du : δ ≤ 1
  low : δ*(2*M*G^2)^2 ≤ 1
  loss : (1-δ)^K ≤ 1/(32*M)
  size : ((M:ℝ)*(K+1))^2 ≤ n

#print axioms BlockParam
end
end Thin

