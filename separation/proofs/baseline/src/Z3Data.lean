import S3Base
import U3Base

namespace Thin
open Batch2 Real BinaryReduction.FrontTwoBatch
noncomputable section

structure Param (n M : ℕ) (s : ℝ) where
  p : ℝ
  η : ℝ
  l : ℝ
  H : ℝ
  L : ℕ
  hp : 0 < p
  pu : p ≤ 1
  pm : 1 ≤ p*M
  he : 0 < η
  eu : η ≤ 1/4
  ld : 0 < l
  lu : l ≤ p/4
  hh : 0 ≤ H
  can : 1 ≤ p*H
  lo : n*p ≤ (L:ℝ)
  hi : (L:ℝ) ≤ 2*n*p
  m : 4096 ≤ (M:ℝ)
  lg : 4*log n ≤ (M:ℝ)
  size : (M:ℝ)^6 ≤ n
  weight : (n:ℝ)*M^2 ≤ exp (η*(H-2*η*M))
  error : (M:ℝ)^8 * exp (4*l^2/p*M) ≤ exp (l*H)
  goal : 4*(6*H+4) ≤ s*M

#print axioms Param
end
end Thin
