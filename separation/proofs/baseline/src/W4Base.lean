import W4Data
import S3Cancel
import Z3Moment

namespace Thin
open Batch2 Real BinaryReduction.FrontTwoBatch Finset
noncomputable section
variable {n M : ℕ} {s : ℝ} {P : Param n M s}

def sideSum (v : ShowGame n) (b : Bool) := ∑ i : Fin n, (v.labels (b,i)).w

def baseProb (v : ShowGame n) (c : Cell n) :=
  ((v.labels (true,c.1)).w / sideSum v true) *
  ((v.labels (false,c.2)).w / sideSum v false)

def accept (U : BlockParam P) (v v' : ShowGame n) (c : Cell n) :=
  (mass v' (true,c.1) / ((v.labels (true,c.1)).w * U.G)) *
  (mass v' (false,c.2) / ((v.labels (false,c.2)).w * U.G))

theorem BlockParam.g_one (U : BlockParam P) : 1 ≤ U.G := by
  have e := P.he
  rw [U.g]
  exact Real.one_le_exp (by positivity)

theorem BlockParam.g_pos (U : BlockParam P) : 0 < U.G :=
  zero_lt_one.trans_le U.g_one
#print axioms BlockParam.g_one
end
end Thin