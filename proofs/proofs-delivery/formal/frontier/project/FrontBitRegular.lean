import FrontBitBlocks
import FrontBitPay

namespace Paper01.FrontBitBlocks
open ValueQueryModel
noncomputable section

theorem regular {n d : ℕ} [NeZero d] (A : MatrixInput n)
    (onGrid : ∀ i j, (ones d (A i j):ℚ) = (d:ℚ)*A i j ∧ ones d (A i j) ≤ d) :
    FrontBitPay.Regular A (matrix d A) where
  row_sum i j a := by
    simpa only [FrontBitPay.idx, matrix_idx] using
      (show (∑ b, entry (A i j) a b) = (d:ℚ)*A i j from
        row_sum _ (onGrid i j).1 (onGrid i j).2 a)
  col_sum i j b := by
    simpa only [FrontBitPay.idx, matrix_idx] using
      (show (∑ a, entry (A i j) a b) = (d:ℚ)*A i j from
        col_sum _ (onGrid i j).1 (onGrid i j).2 b)

end
end Paper01.FrontBitBlocks
