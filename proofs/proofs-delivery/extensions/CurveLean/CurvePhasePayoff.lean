import CurvePhaseCompiler
import FrontBitRegular
import TightImplemented
import WholeModel

/-! Payoff transfer for the public circulant encoding of an arbitrary
bounded rational input. The virtual board has block averages exactly equal
to the rounded entry, including when the given input is off the grid. -/
namespace Paper01.CurvePhasePayoff
open ValueQueryModel BinaryReduction.WholeWindow Upper.IntervalSolver
noncomputable section

def label (n d : ℕ) (u : Fin (n*d)) : Fin n :=
  (finProdFinEquiv.symm u : Fin n × Fin d).1

def encode (n d : ℕ) [NeZero d] (u v : Fin (n*d)) (q : ℚ) : ℚ :=
  FrontBitBlocks.entry q (finProdFinEquiv.symm u : Fin n × Fin d).2
    (finProdFinEquiv.symm v : Fin n × Fin d).2

def rounded {n : ℕ} (d : ℕ) (A : MatrixInput n) : MatrixInput n :=
  fun i j => (FrontBitBlocks.ones d (A i j) : ℚ)/d

def virtual {n : ℕ} (d : ℕ) [NeZero d] (A : MatrixInput n) :=
  TightBlock.bitBoard (CurvePhaseCompiler.lift (label n d) (encode n d) (fun p => A p.1 p.2))

theorem virtual_real {n : ℕ} (d : ℕ) [NeZero d] (A : MatrixInput n) :
    TightMWReadout.board (virtual d A) = FrontBitPay.arr (FrontBitBlocks.matrix d A) := by
  funext i j
  change (if decide (FrontBitBlocks.matrix d A i j = 1) then (1:ℝ) else 0) =
    ((FrontBitBlocks.matrix d A i j : ℚ):ℝ)
  rcases FrontBitBlocks.matrix_binary (d:=d) A i j with h | h <;> simp [h]

theorem regular {n : ℕ} (d : ℕ) [NeZero d] (A : MatrixInput n) (hA : Allowed .rational A) :
    FrontBitPay.Regular (rounded d A) (FrontBitBlocks.matrix d A) := by
  have hd : (d:ℚ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have cap (i j : Fin n) : FrontBitBlocks.ones d (A i j) ≤ d := by
    have h : (d:ℚ)*A i j ≤ (d:ℚ) := by
      simpa using mul_le_mul_of_nonneg_left (hA i j).2 (Nat.cast_nonneg d : (0:ℚ) ≤ d)
    exact Nat.floor_le_of_le h
  have scale (i j : Fin n) : (d:ℚ)*rounded d A i j = (FrontBitBlocks.ones d (A i j):ℚ) := by
    unfold rounded
    field_simp [hd]
  constructor
  · intro i j u
    simpa only [FrontBitPay.idx, FrontBitBlocks.matrix_idx, FrontBitBlocks.entry, scale] using
      FrontCirculant.row_sum (cap i j) u
  · intro i j v
    simpa only [FrontBitPay.idx, FrontBitBlocks.matrix_idx, FrontBitBlocks.entry, scale] using
      FrontCirculant.col_sum (cap i j) v

def decode (n d : ℕ) (p : ℝ × (TightPool.Dist (n*d) × TightPool.Dist (n*d))) : Output .both n :=
  (p.1, FrontBitPay.compress (Upper.OutputMatch.lowerModelStrategy p.2.1),
    FrontBitPay.compress (Upper.OutputMatch.lowerModelStrategy p.2.2))

theorem value_eq {n : ℕ} (d : ℕ) [NeZero d] (A : MatrixInput n) (hA : Allowed .rational A) :
    gameValue (TightMWReadout.board (virtual d A)) = gameValue (FrontBitPay.arr (rounded d A)) := by
  rw [virtual_real, FrontBitPay.value_eq (regular d A hA)]

theorem gap_le {n : ℕ} [NeZero n] (d : ℕ) [NeZero d] [NeZero (n*d)]
    (A : MatrixInput n) (hA : Allowed .rational A) (x y : TightPool.Dist (n*d)) :
    fullGap (FrontBitPay.arr (rounded d A))
      (Upper.OutputMatch.upperModelStrategy (FrontBitPay.compress (Upper.OutputMatch.lowerModelStrategy x)))
      (Upper.OutputMatch.upperModelStrategy (FrontBitPay.compress (Upper.OutputMatch.lowerModelStrategy y))) ≤
        fullGap (TightMWReadout.board (virtual d A)) x y := by
  rw [virtual_real]
  exact FrontBitPay.gap_le (regular d A hA) (Upper.OutputMatch.lowerModelStrategy x)
    (Upper.OutputMatch.lowerModelStrategy y)

theorem report_transfer {n : ℕ} [NeZero n] (d : ℕ) [NeZero d] [NeZero (n*d)]
    (A : MatrixInput n) (hA : Allowed .rational A)
    (p : ℝ × (TightPool.Dist (n*d) × TightPool.Dist (n*d))) (τ : ℝ)
    (hv : |p.1 - gameValue (TightMWReadout.board (virtual d A))| ≤ τ/2)
    (hg : fullGap (TightMWReadout.board (virtual d A)) p.2.1 p.2.2 ≤ τ) :
    Good (rounded d A) τ .both (decode n d p) := by
  rw [value_eq d A hA] at hv
  exact ⟨hv, (gap_le d A hA _ _).trans hg⟩

#print axioms value_eq
#print axioms gap_le
#print axioms report_transfer
end
end Paper01.CurvePhasePayoff
