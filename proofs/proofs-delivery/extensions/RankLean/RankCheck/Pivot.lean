import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Rank

/-! The exact pivot argument of Appendix J.1 over any field.  The row and
column labels are inputs; injectivity follows from the minor's nonzero
determinant wherever needed. -/

namespace RankCheck.Pivot

open Matrix

variable {F U V P : Type*} [Field F] [Fintype P] [DecidableEq P]

/-- The interpolated payoff at a physical address, using its cross with the
stored rows and columns only. -/
noncomputable def prediction (A : Matrix U V F) (rows : P → U) (cols : P → V)
    (i : U) (j : V) : F :=
  let w := A.submatrix rows cols
  let r := A.submatrix (fun _ : Unit => i) cols
  let c := A.submatrix rows (fun _ : Unit => j)
  (r * w⁻¹ * c) () ()

theorem prediction_factorization (A : Matrix U V F) (rows : P → U) (cols : P → V) :
    prediction A rows cols =
      A.submatrix id cols * (A.submatrix rows cols)⁻¹ * A.submatrix rows id := by
  ext i j
  rfl

/-- Operations between batches can use any completion of the saved rows
and columns, since every such completion gives the identical surrogate. -/
theorem prediction_observable {A B : Matrix U V F} (rows : P → U) (cols : P → V)
    (hr : ∀ p j, A (rows p) j = B (rows p) j)
    (hc : ∀ i p, A i (cols p) = B i (cols p)) :
    prediction A rows cols = prediction B rows cols := by
  have hleft : A.submatrix id cols = B.submatrix id cols := Matrix.ext hc
  have hright : A.submatrix rows id = B.submatrix rows id := Matrix.ext hr
  have hminor : A.submatrix rows cols = B.submatrix rows cols :=
    Matrix.ext (fun p q => hr p (cols q))
  rw [prediction_factorization A, prediction_factorization B, hleft, hminor, hright]

/-- A surrogate always has rank at most the number of pivot indices,
independently of the rank of the unknown input. -/
theorem rank_prediction_le [Fintype V] (A : Matrix U V F) (rows : P → U) (cols : P → V) :
    (show Matrix U V F from prediction A rows cols).rank ≤ Fintype.card P := by
  rw [prediction_factorization]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

def appendLabel {X : Type*} (f : P → X) (x : X) : P ⊕ Unit → X :=
  Sum.elim f (fun _ => x)

theorem det_append (A : Matrix U V F) (rows : P → U) (cols : P → V)
    (hw : (A.submatrix rows cols).det ≠ 0) (i : U) (j : V) :
    (A.submatrix (appendLabel rows i) (appendLabel cols j)).det =
      (A.submatrix rows cols).det * (A i j - prediction A rows cols i j) := by
  classical
  let W := A.submatrix rows cols
  let R := A.submatrix (fun _ : Unit => i) cols
  let C := A.submatrix rows (fun _ : Unit => j)
  let D := A.submatrix (fun _ : Unit => i) (fun _ : Unit => j)
  let _ : Invertible W := W.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hw)
  have blocks : A.submatrix (appendLabel rows i) (appendLabel cols j) =
      Matrix.fromBlocks W C R D := by
    ext u v
    cases u <;> cases v <;> rfl
  rw [blocks, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv,
    Matrix.det_unique (D - R * W⁻¹ * C)]
  rfl

theorem witness_grows_minor (A : Matrix U V F) (rows : P → U) (cols : P → V)
    (hw : (A.submatrix rows cols).det ≠ 0) (i : U) (j : V)
    (hij : A i j ≠ prediction A rows cols i j) :
    (A.submatrix (appendLabel rows i) (appendLabel cols j)).det ≠ 0 := by
  rw [det_append A rows cols hw i j]
  exact mul_ne_zero hw (sub_ne_zero.mpr hij)

/-- A discrepant entry is outside both previously stored sets of labels. -/
theorem fresh_witness (A : Matrix U V F) (rows : P → U) (cols : P → V)
    (hw : (A.submatrix rows cols).det ≠ 0) (i : U) (j : V)
    (hij : A i j ≠ prediction A rows cols i j) :
    (∀ p, rows p ≠ i) ∧ (∀ p, cols p ≠ j) := by
  let B := A.submatrix (appendLabel rows i) (appendLabel cols j)
  have hB : B.det ≠ 0 := witness_grows_minor A rows cols hw i j hij
  constructor
  · intro p h
    apply hB
    apply Matrix.det_zero_of_row_eq (i := Sum.inl p) (j := Sum.inr ()) (by simp)
    ext v
    change A (rows p) _ = A i _
    rw [h]
  · intro p h
    apply hB
    apply Matrix.det_zero_of_column_eq (i := Sum.inl p) (j := Sum.inr ()) (by simp)
    intro u
    change A _ (cols p) = A _ j
    rw [h]

theorem agrees_on_cross (A : Matrix U V F) (rows : P → U) (cols : P → V)
    (hw : (A.submatrix rows cols).det ≠ 0) :
    (∀ p j, A (rows p) j = prediction A rows cols (rows p) j) ∧
      (∀ i p, A i (cols p) = prediction A rows cols i (cols p)) := by
  constructor
  · intro p j
    by_contra h
    exact (fresh_witness A rows cols hw _ _ h).1 p rfl
  · intro i p
    by_contra h
    exact (fresh_witness A rows cols hw _ _ h).2 p rfl

theorem empty_start (A : Matrix U V F) :
    (A.submatrix (Fin.elim0 : Fin 0 → U) (Fin.elim0 : Fin 0 → V)).det = 1 ∧
    prediction A (Fin.elim0 : Fin 0 → U) (Fin.elim0 : Fin 0 → V) =
      (0 : Matrix U V F) := by
  refine ⟨Matrix.det_isEmpty, ?_⟩
  ext i j
  simp [prediction, Matrix.mul_apply]

theorem rank_grows [Fintype V] (A : Matrix U V F) (rows : P → U) (cols : P → V)
    (hw : (A.submatrix rows cols).det ≠ 0) (i : U) (j : V)
    (hij : A i j ≠ prediction A rows cols i j) : Fintype.card P + 1 ≤ A.rank := by
  let B := A.submatrix (appendLabel rows i) (appendLabel cols j)
  have hu := B.isUnit_iff_isUnit_det.mpr
    (isUnit_iff_ne_zero.mpr (witness_grows_minor A rows cols hw i j hij))
  have h := A.rank_submatrix_le (appendLabel rows i) (appendLabel cols j)
  change B.rank ≤ A.rank at h
  rw [B.rank_of_isUnit hu, Fintype.card_sum, Fintype.card_unit] at h
  exact h

/-- Relabeling both axes of the enlarged minor by the same equivalence
preserves its determinant.  In particular the next stage can use Fin (k+1). -/
theorem witness_grows_minor_reindex {Q : Type*} [Fintype Q] [DecidableEq Q]
    (e : Q ≃ P ⊕ Unit) (A : Matrix U V F) (rows : P → U) (cols : P → V)
    (hw : (A.submatrix rows cols).det ≠ 0) (i : U) (j : V)
    (hij : A i j ≠ prediction A rows cols i j) :
    (A.submatrix (appendLabel rows i ∘ e) (appendLabel cols j ∘ e)).det ≠ 0 := by
  let B := A.submatrix (appendLabel rows i) (appendLabel cols j)
  change (B.submatrix e e).det ≠ 0
  rw [Matrix.det_submatrix_equiv_self]
  exact witness_grows_minor A rows cols hw i j hij

/-- At full true rank the data on the stored cross already determine all payoffs. -/
theorem exact_at_rank [Fintype V] (A : Matrix U V F) (rows : P → U) (cols : P → V)
    (hw : (A.submatrix rows cols).det ≠ 0) (hr : A.rank ≤ Fintype.card P) :
    A = prediction A rows cols := by
  ext i j
  by_contra hij
  exact (Nat.not_succ_le_self _) ((rank_grows A rows cols hw i j hij).trans hr)

end RankCheck.Pivot
