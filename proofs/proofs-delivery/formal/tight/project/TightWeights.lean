import TightMWBasic
import UniformTriple

namespace Paper01.TightWeights
open TightMW
noncomputable section
variable {n : ℕ} [NeZero n]

def rowDist (A : Board n) {η : ℝ} (he : 0 ≤ η) (base : Hist n) : stdSimplex ℝ (Fin n) :=
  ⟨rowP A η base,fun i => (rowP_pos A he base i).le, rowP_sum A he base⟩

def colDist (A : Board n) {η : ℝ} (he : 0 ≤ η) (base : Hist n) : stdSimplex ℝ (Fin n) :=
  ⟨colP A η base,fun i => (colP_pos A he base i).le, colP_sum A he base⟩

def multiplier (η : ℝ) (k t : ℕ) := (1+η)^(min t k)/(1+η)^k

theorem mult_bounds {η : ℝ} (he : 0 ≤ η) (k t : ℕ) :
    1/(1+η)^k ≤ multiplier η k t ∧ multiplier η k t ≤ 1 := by
  have p : 0 < (1+η)^k := by positivity
  have u : 1 ≤ 1+η := by linarith
  exact ⟨(div_le_div_iff_of_pos_right p).mpr (one_le_pow₀ u),
    (div_le_one p).mpr (pow_le_pow_right₀ u (Nat.min_le_right ..))⟩

omit [NeZero n] in
theorem row_append (A : Board n) (η : ℝ) (cut base : Hist n) (i : Fin n) :
    w A η (cut++base) i = w A η cut i * w A η base i := by
  simp [w,rowScore,List.countP_append,pow_add]

omit [NeZero n] in
theorem col_append (A : Board n) (η : ℝ) (cut base : Hist n) (j : Fin n) :
    z A η (cut++base) j = z A η cut j * z A η base j := by
  simp [z,colScore,List.countP_append,pow_add]

theorem row_tilt (A : Board n) {η : ℝ} (he : 0 ≤ η)
    (k : ℕ) (cut base : Hist n) (hc : cut.length ≤ k) (i : Fin n) :
    let p := rowP A η base
    let a := fun j => multiplier η k (rowScore A cut j)
    p i * a i / (∑ j, p j * a j) = rowP A η (cut++base) i := by
  dsimp only
  have den : ws A η base * (1+η)^k ≠ 0 := by
    exact mul_ne_zero (ws_pos A he _).ne' (pow_ne_zero _ (by linarith))
  have h (j : Fin n) : rowP A η base j * multiplier η k (rowScore A cut j) =
      w A η (cut++base) j / (ws A η base * (1+η)^k) := by
    have hs : rowScore A cut j ≤ k := le_trans List.countP_le_length hc
    rw [row_append, multiplier, Nat.min_eq_left hs]
    unfold rowP w
    ring
  simp only [h,← Finset.sum_div]
  change (_ / _) / (ws A η (cut++base) / _) = _
  rw [div_div_div_cancel_right₀ den]
  rfl

theorem col_tilt (A : Board n) {η : ℝ} (he : 0 ≤ η)
    (k : ℕ) (cut base : Hist n) (hc : cut.length ≤ k) (i : Fin n) :
    let p := colP A η base
    let a := fun j => multiplier η k (colScore A cut j)
    p i * a i / (∑ j, p j * a j) = colP A η (cut++base) i := by
  dsimp only
  have den : zs A η base * (1+η)^k ≠ 0 := by
    exact mul_ne_zero (zs_pos A he _).ne' (pow_ne_zero _ (by linarith))
  have h (j : Fin n) : colP A η base j * multiplier η k (colScore A cut j) =
      z A η (cut++base) j / (zs A η base * (1+η)^k) := by
    have hs : colScore A cut j ≤ k := le_trans List.countP_le_length hc
    rw [col_append, multiplier, Nat.min_eq_left hs]
    unfold colP z
    ring
  simp only [h,← Finset.sum_div]
  change (_ / _) / (zs A η (cut++base) / _) = _
  rw [div_div_div_cancel_right₀ den]
  rfl

end
end Paper01.TightWeights
