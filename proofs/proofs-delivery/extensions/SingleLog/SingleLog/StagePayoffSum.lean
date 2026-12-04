import SingleLog.CumulativeBounds

/-! Paired microstep gains sum to the omitted-stage gains recorded by the
cumulative scanner, including copies which were asleep for the entire stage. -/
namespace Paper01.SingleLog.StagePayoffSum
open Finset RectangleRun CumulativeScan CumulativeBounds
open scoped BigOperators
noncomputable section
variable {n K T m : ℕ} {W Y : Type}

def rowDiff (A : Table n) (v : Moves n K W) (i : Fin n) (z : Fin K) : ℝ :=
  (A (i, v.col z) : ℝ) - A (v.row z, v.col z)

def colDiff (A : Table n) (v : Moves n K W) (j : Fin n) (z : Fin K) : ℝ :=
  (A (v.row z, v.col z) : ℝ) - A (v.row z, j)

private theorem diff_mem {x y : ℚ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    -1 ≤ (x : ℝ) - y ∧ (x : ℝ) - y ≤ 1 := by
  constructor
  · exact_mod_cast (by linarith [hx.1,hy.2] : -1 ≤ x - y)
  · exact_mod_cast (by linarith [hx.2,hy.1] : x - y ≤ 1)

theorem rowDiff_mem (A : Table n) (v : Moves n K W) (i : Fin n) (z : Fin K)
    (hA : ∀ c, 0 ≤ A c ∧ A c ≤ 1) :
    -1 ≤ rowDiff A v i z ∧ rowDiff A v i z ≤ 1 :=
  diff_mem (hA _) (hA _)

theorem colDiff_mem (A : Table n) (v : Moves n K W) (j : Fin n) (z : Fin K)
    (hA : ∀ c, 0 ≤ A c ∧ A c ≤ 1) :
    -1 ≤ colDiff A v j z ∧ colDiff A v j z ≤ 1 :=
  diff_mem (hA _) (hA _)

theorem sum_rowDiff (A : Table n) (v : Moves n K W) (i : Fin n) :
    ∑ z, rowDiff A v i z = (K : ℝ) * (rowGain v A i : ℝ) := by
  by_cases h : K = 0
  · subst K
    simp
  have hk : (K : ℝ) ≠ 0 := by exact_mod_cast h
  simp only [rowDiff, sum_sub_distrib, rowGain, baseline, Rat.cast_sub, Rat.cast_div,
    Rat.cast_natCast, Rat.cast_sum]
  field_simp

theorem sum_colDiff (A : Table n) (v : Moves n K W) (j : Fin n) :
    ∑ z, colDiff A v j z = (K : ℝ) * (colGain v A j : ℝ) := by
  by_cases h : K = 0
  · subst K
    simp
  have hk : (K : ℝ) ≠ 0 := by exact_mod_cast h
  simp only [colDiff, sum_sub_distrib, colGain, baseline, Rat.cast_sub, Rat.cast_div,
    Rat.cast_natCast, Rat.cast_sum]
  field_simp

theorem masked_row_sum (L : Local n T K m W Y) (A : Table n) (i : Fin n)
    (q : Fin T) (a : ℕ) :
    (∑ z, if i ∈ L.algorithm.rows (L.algorithm.stage A a) ∧ q.val ≠ a then
      rowDiff A (L.selections A a) i z else 0) =
    (K : ℝ) * (if i ∈ L.algorithm.rows (L.algorithm.stage A a) then
      omitted (rowDelta L A) i q a else 0) := by
  by_cases kept : i ∈ L.algorithm.rows (L.algorithm.stage A a)
  · by_cases skip : q.val = a <;>
      simp [kept, skip, omitted, rowDelta, sum_rowDiff]
  · simp [kept]

theorem masked_col_sum (L : Local n T K m W Y) (A : Table n) (j : Fin n)
    (q : Fin T) (a : ℕ) :
    (∑ z, if j ∈ L.algorithm.cols (L.algorithm.stage A a) ∧ q.val ≠ a then
      colDiff A (L.selections A a) j z else 0) =
    (K : ℝ) * (if j ∈ L.algorithm.cols (L.algorithm.stage A a) then
      omitted (colDelta L A) j q a else 0) := by
  by_cases kept : j ∈ L.algorithm.cols (L.algorithm.stage A a)
  · by_cases skip : q.val = a <;>
      simp [kept, skip, omitted, colDelta, sum_colDiff]
  · simp [kept]

#print axioms masked_row_sum
#print axioms masked_col_sum
end
end Paper01.SingleLog.StagePayoffSum
