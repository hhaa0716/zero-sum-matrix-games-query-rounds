import RankCheck.GridHadamard
import Mathlib.LinearAlgebra.Matrix.Rank

namespace RankCheck

open scoped BigOperators

/-- In the multilinear expansion, terms with too many unperturbed rows vanish. -/
private theorem mixed_zero {k r : ℕ} (B E : Matrix (Fin k) (Fin k) ℝ)
    (hrank : B.rank ≤ r) (s : Finset (Fin k)) (hs : r < s.card) :
    Matrix.det (s.piecewise B E) = 0 := by
  classical
  by_contra hn
  have hli := Matrix.linearIndependent_rows_of_det_ne_zero hn
  have hsub : LinearIndependent ℝ ((B.submatrix (Subtype.val : s → Fin k) id).row) := by
    have heq : (B.submatrix (Subtype.val : s → Fin k) id).row =
        ((s.piecewise B E) ∘ (Subtype.val : s → Fin k)) := by
      ext i j
      simp [Matrix.row, Finset.piecewise]
    rw [heq]
    exact hli.comp (Subtype.val : s → Fin k) Subtype.val_injective
  have heq := hsub.rank_matrix
  have hle := B.rank_submatrix_le (Subtype.val : s → Fin k) id
  rw [heq, Fintype.card_coe] at hle
  omega

/-- An entrywise perturbation of radius e around a rank-r matrix has small
determinant. The constants come from expansion over the choice of rows,
followed by Hadamard on each non-vanishing term. -/
theorem det_le_of_approx_rank {k r : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ) {e : ℝ}
    (he : 0 ≤ e) (he1 : e ≤ 1) (hA : ∀ i j, |A i j| ≤ 1)
    (herr : ∀ i j, |A i j - B i j| ≤ e) (hrank : B.rank ≤ r) :
    |A.det| ≤ (4 * Real.sqrt k)^k * e^(k-r) := by
  classical
  let E := A - B
  have hB (i j) : |B i j| ≤ 2 := by
    have h₁ := abs_le.mp (herr i j)
    have h₂ := abs_le.mp (hA i j)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have expansion : A.det =
      ∑ s : Finset (Fin k), Matrix.det (s.piecewise B E) := by
    have hBE : A = B + E := by simp [E]
    calc
      _ = (B + E).det := congrArg Matrix.det hBE
      _ = _ := Matrix.detRowAlternating.map_add_univ B E
  have term (s : Finset (Fin k)) :
      |Matrix.det (s.piecewise B E)| ≤
        (Real.sqrt k)^k * 2^k * e^(k-r) := by
    by_cases hs : r < s.card
    · rw [mixed_zero B E hrank s hs, abs_zero]
      positivity
    have hn : s.card ≤ k := by simpa using s.card_le_univ
    let b : Fin k → ℝ := fun i => if i ∈ s then 2 else e
    have hb₀ (i) : 0 ≤ b i := by dsimp [b]; split <;> positivity
    have hbm (i j) : |(s.piecewise B E : Matrix _ _ ℝ) i j| ≤ b i := by
      by_cases hi : i ∈ s
      · simpa [b, Finset.piecewise, hi] using hB i j
      · simpa [b, Finset.piecewise, hi, E] using herr i j
    have hbprod : ∏ i, b i = 2^s.card * e^(k-s.card) := by
      rw [← Finset.prod_mul_prod_compl s b]
      congr 1
      · calc
          _ = ∏ _i ∈ s, (2:ℝ) := Finset.prod_congr rfl fun i hi => by simp [b, hi]
          _ = _ := by simp
      · calc
          _ = ∏ _i ∈ sᶜ, e := Finset.prod_congr rfl fun i hi => by
            simp only [Finset.mem_compl] at hi
            simp [b, hi]
          _ = _ := by simp [Finset.card_compl]
    calc
      _ ≤ _ := gridHadamardRowBound _ b hb₀ hbm
      _ = (Real.sqrt k)^k * (2^s.card * e^(k-s.card)) := by
        rw [Finset.prod_mul_distrib, hbprod]; simp
      _ ≤ (Real.sqrt k)^k * (2^k * e^(k-r)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul (pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) hn)
          (pow_le_pow_of_le_one he he1 (by omega)) (by positivity) (by positivity)
      _ = _ := by ring
  calc
    |A.det| = |∑ s : Finset (Fin k), Matrix.det (s.piecewise B E)| := by rw [expansion]
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s : Finset (Fin k), (Real.sqrt k)^k * 2^k * e^(k-r) :=
      Finset.sum_le_sum fun s _ => term s
    _ = _ := by simp [show (4:ℝ) = 2*2 by norm_num, mul_pow, Fintype.card_finset]; ring

end RankCheck


