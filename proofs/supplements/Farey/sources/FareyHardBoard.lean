import NearBoardGame
import FrontBitRegular
import PairPadGame
import GapRationalProtocol

/-! A local transformation of the hidden binary boards into an adjacent
Farey pair of the requested dimension. Each output entry is a fixed
function of a single input bit, including entries in duplicated actions. -/
namespace Paper01.FareyHardBoard
open ValueQueryModel PathCollision HiddenPath Upper
noncomputable section

variable {N D n : ℕ} [NeZero N] [NeZero D] [NeZero n]

def affine (D : ℕ) (q : ℚ) : ℚ := 1 / D + (1 - 1 / D) * q

def liftBoard (fit : N * D ≤ n) (A : MatrixInput N) : MatrixInput n :=
  PairPadGame.pad fit (FrontBitBlocks.matrix D (fun i j => affine D (A i j)))

def baseCell (fit : N * D ≤ n) (p : Cell n) : Cell N :=
  ((finProdFinEquiv.symm (PairPadGame.project fit p.1)).1,
   (finProdFinEquiv.symm (PairPadGame.project fit p.2)).1)

def response (fit : N * D ≤ n) (p : Cell n) (q : ℚ) : ℚ :=
  FrontBitBlocks.entry (affine D q)
    (finProdFinEquiv.symm (PairPadGame.project fit p.1)).2
    (finProdFinEquiv.symm (PairPadGame.project fit p.2)).2

omit [NeZero n] in
theorem cell_eq (fit : N * D ≤ n) (A : MatrixInput N) (p : Cell n) :
    liftBoard fit A p.1 p.2 =
      response fit p (A (baseCell fit p).1 (baseCell fit p).2) := rfl

omit [NeZero n] in
theorem binary (fit : N * D ≤ n) (A : MatrixInput N) :
    NearModel.Binary (liftBoard fit A) :=
  PairPadGame.binary fit (FrontBitBlocks.matrix_binary _)

omit [NeZero D] in
private theorem payoff_affine {I : Type} [Fintype I] (x : Strategy I)
    (f : I → ℚ) : payoff x (fun i => affine D (f i)) = affine D (payoff x f) := by
  unfold payoff affine
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, x.total, one_mul]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

omit [NeZero N] [NeZero D] in
private theorem affine_cert (hD : 2 ≤ D) {A : MatrixInput N} {v : ℚ}
    (cert : HasValue A v) : HasValue (fun i j => affine D (A i j)) (affine D v) := by
  obtain ⟨x,y,hx,hy⟩ := cert
  have dpos : 0 < (D : ℚ) := by exact_mod_cast (show 0 < D by omega)
  have hd : (1 : ℚ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  have mono : Monotone (affine D) := by
    intro a b h
    exact add_le_add_right (mul_le_mul_of_nonneg_left h
      (sub_nonneg.mpr ((div_le_iff₀ dpos).mpr (by simpa using hd)))) _
  refine ⟨x,y,fun j => ?_,fun i => ?_⟩
  · rw [payoff_affine]; exact mono (hx j)
  · rw [payoff_affine]; exact mono (hy i)

omit [NeZero N] in
private theorem grid (A : MatrixInput N) (bits : NearModel.Binary A)
    (i j : Fin N) :
    (FrontBitBlocks.ones D (affine D (A i j)) : ℚ) = (D : ℚ) * affine D (A i j) ∧
      FrontBitBlocks.ones D (affine D (A i j)) ≤ D := by
  have hd : (D : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne D
  rcases bits i j with h | h
  · simp [h, affine, FrontBitBlocks.ones, hd]
    exact Nat.one_le_iff_ne_zero.mpr (NeZero.ne D)
  · simp [h, affine, FrontBitBlocks.ones]

private theorem lift_value (hD : 2 ≤ D) (fit : N * D ≤ n) {A : MatrixInput N}
    (bits : NearModel.Binary A) {v : ℚ} (cert : HasValue A v) :
    GapRationalProtocol.val (liftBoard fit A) = (affine D v : ℚ) := by
  let B := FrontBitBlocks.matrix D (fun i j => affine D (A i j))
  have block : GapRationalProtocol.val B = (affine D v : ℚ) :=
    (FrontBitPay.value_eq (FrontBitBlocks.regular _ (grid A bits))).trans
      (OutputMatch.certified_value (affine_cert hD cert))
  have good : NearModel.Good B 0 .value (GapRationalProtocol.val B) := by
    change |GapRationalProtocol.val B - GapRationalProtocol.val B| ≤ 0
    simp
  have pad := (PairPadGame.good_iff fit B 0 .value (GapRationalProtocol.val B)).2 good
  change |GapRationalProtocol.val B - GapRationalProtocol.val (liftBoard fit A)| ≤ 0 at pad
  have eq : GapRationalProtocol.val B = GapRationalProtocol.val (liftBoard fit A) :=
    sub_eq_zero.mp (abs_nonpos_iff.mp pad)
  exact eq.symm.trans block

theorem weak_value (hD : 2 ≤ D) (fit : N * D ≤ n) {t : ℕ → ℕ}
    (ht : NearBoards.Thresholds N ((D - 1)^2) t) (row col : Equiv.Perm (Fin N)) :
    GapRationalProtocol.val (liftBoard fit (NearBoards.board ((D-1)^2) t row col false)) = 1 / (D : ℝ) := by
  have v := lift_value hD fit (NearBoards.binary _ _ _ _ _) (NearBoards.weak_value ht row col)
  simpa [affine] using v

theorem strong_value (hD : 2 ≤ D) (fit : N * D ≤ n) {t : ℕ → ℕ}
    (ht : NearBoards.Thresholds N ((D - 1)^2) t) (row col : Equiv.Perm (Fin N)) :
    GapRationalProtocol.val (liftBoard fit (NearBoards.board ((D-1)^2) t row col true)) =
      1 / ((D : ℝ) - 1) := by
  rw [lift_value hD fit (NearBoards.binary _ _ _ _ _) (NearBoards.strong_value ht row col)]
  have hp : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hd : (D : ℝ) ≠ 0 := by linarith
  have he : (D : ℝ)-1 ≠ 0 := by linarith
  unfold affine
  push_cast [Nat.cast_sub (show 1 ≤ D by omega)]
  field_simp
  ring

theorem promised (hD : 2 ≤ D) (fit : N * D ≤ n) {t : ℕ → ℕ}
    (ht : NearBoards.Thresholds N ((D - 1)^2) t) (row col : Equiv.Perm (Fin N)) (b : Bool) :
    GapRationalProtocol.Promise n D 0 (liftBoard fit (NearBoards.board ((D-1)^2) t row col b)) := by
  refine ⟨GapRationalProtocol.val (liftBoard fit (NearBoards.board ((D-1)^2) t row col b)), ?_, by simp⟩
  cases b with
  | false =>
    rw [weak_value hD fit ht row col]
    refine ⟨1,D,by omega,le_rfl,?_⟩
    simp [show (D:ℝ) ≠ 0 by exact_mod_cast NeZero.ne D]
  | true =>
    rw [strong_value hD fit ht row col]
    refine ⟨1,D-1,by omega,by omega,?_⟩
    have hd : (2:ℝ) ≤ D := by exact_mod_cast hD
    simp [Nat.cast_sub (show 1 ≤ D by omega), show (D:ℝ)-1 ≠ 0 by linarith]

#print axioms cell_eq
#print axioms binary
#print axioms weak_value
#print axioms strong_value
#print axioms promised
end
end Paper01.FareyHardBoard
