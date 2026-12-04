import FrontBitGrid
import FrontCirculant
import NearModel

/-! Entrywise binary expansion using circulant blocks with row and column
sums equal to the common denominator times the original payoff. -/
namespace Paper01.FrontBitBlocks
open ValueQueryModel
noncomputable section

variable {n d : ℕ} [NeZero d]

def entry (q : ℚ) (u v : Fin d) : ℚ := FrontCirculant.raw (ones d q) u v

theorem binary (q : ℚ) (u v : Fin d) : entry q u v = 0 ∨ entry q u v = 1 :=
  FrontCirculant.binary _ _ _

theorem row_sum (q : ℚ) (he : (ones d q : ℚ) = (d:ℚ)*q) (hb : ones d q ≤ d)
    (u : Fin d) : (∑ v, entry q u v) = (d:ℚ)*q :=
  (FrontCirculant.row_sum hb u).trans he

theorem col_sum (q : ℚ) (he : (ones d q : ℚ) = (d:ℚ)*q) (hb : ones d q ≤ d)
    (v : Fin d) : (∑ u, entry q u v) = (d:ℚ)*q :=
  (FrontCirculant.col_sum hb v).trans he

def matrix (d : ℕ) [NeZero d] (A : MatrixInput n) (i j : Fin (n*d)) : ℚ :=
  let r := finProdFinEquiv.symm i
  let c := finProdFinEquiv.symm j
  entry (A r.1 c.1) r.2 c.2

@[simp] theorem matrix_idx (A : MatrixInput n) (i j : Fin n) (a b : Fin d) :
    matrix d A (finProdFinEquiv (i,a)) (finProdFinEquiv (j,b)) = entry (A i j) a b := by
  simp [matrix]

theorem matrix_binary (A : MatrixInput n) : NearModel.Binary (matrix d A) :=
  fun _ _ => binary _ _ _

end
end Paper01.FrontBitBlocks
