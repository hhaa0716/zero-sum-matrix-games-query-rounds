import TightBlock
import TightWeights

/-! Ideal fixed-tape trajectory of consecutive anchored proposal blocks. -/
namespace Paper01.TightOuter
noncomputable section
open TightMW
variable {n d : ℕ} [NeZero n]

def chunk (k : ℕ) (u : ℕ → TightPool.Seeds d × TightPool.Seeds d) (b : ℕ) :
    TightBlock.Tape k d := fun i => u (b*k+i.val)

def outer (A : Board n) (η : ℝ) (he : 0≤η) (k d : ℕ)
    (u : ℕ → TightPool.Seeds d × TightPool.Seeds d) : ℕ → Hist n
  | 0 => []
  | b+1 =>
    let h := outer A η he k d u b
    TightBlock.block A η he (TightWeights.rowDist A he h) (TightWeights.colDist A he h)
      (chunk k u b) ++ h

theorem outer_length (A : Board n) (η : ℝ) (he : 0≤η) (k d : ℕ)
    (u : ℕ → TightPool.Seeds d × TightPool.Seeds d) (B : ℕ) :
    (outer A η he k d u B).length = B*k := by
  induction B with
  | zero => simp [outer]
  | succ b ih => simp only [outer, List.length_append, TightBlock.block_length, ih, Nat.succ_mul]; omega

end
end Paper01.TightOuter
