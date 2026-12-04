import RankCheck.Minors
import RankCheck.GridUpper
import RankCheck.GridRegime
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Appendix J.6. An actual minor on a grid of denominator h has a
discrete determinant.  The denominator below is shared by all entries. -/

namespace RankCheck.Grid

open Matrix

/-- No upper bound on the numerators is needed for the integrality step. -/
def OnGrid {U V : Type*} (h : ℕ) (A : Matrix U V ℝ) : Prop :=
  ∀ i j, ∃ z : ℤ, (h : ℝ) * A i j = (z : ℝ)

theorem onGrid_of_finite_grid {U V : Type*} {h : ℕ} (hh : 0 < h) (A : Matrix U V ℝ)
    (hg : ∀ i j, ∃ a : Fin (h+1), A i j = (a.val : ℝ) / h) : OnGrid h A := by
  intro i j
  obtain ⟨a, ha⟩ := hg i j
  refine ⟨a.val, ?_⟩
  rw [ha]
  have hn : (h : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hh)
  push_cast
  field_simp

theorem onGrid_submatrix {U V U' V' : Type*} {h : ℕ} {A : Matrix U V ℝ}
    (hg : OnGrid h A) (ρ : U' → U) (κ : V' → V) :
    OnGrid h (A.submatrix ρ κ) := fun i j ↦ hg (ρ i) (κ j)

/-- The rescaled determinant itself is an integer. -/
theorem det_scaled_integer {k h : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (hg : OnGrid h A) : ∃ z : ℤ, (h : ℝ)^k * A.det = (z : ℝ) := by
  classical
  choose z hz using hg
  let Z : Matrix (Fin k) (Fin k) ℤ := Matrix.of z
  have hm : (h : ℝ) • A = Z.map (fun w : ℤ ↦ (w : ℝ)) := by
    ext i j
    exact hz i j
  refine ⟨Z.det, ?_⟩
  simpa [Matrix.det_smul, ← Int.cast_det] using congrArg Matrix.det hm

/-- The nonzero minor gap in the paper, stated without division. -/
theorem one_le_scaled_abs_det {k h : ℕ} (hh : 0 < h)
    (A : Matrix (Fin k) (Fin k) ℝ) (hg : OnGrid h A) (hd : A.det ≠ 0) :
    1 ≤ (h : ℝ)^k * |A.det| := by
  obtain ⟨z, hz⟩ := det_scaled_integer A hg
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hz' : z ≠ 0 := by
    rintro rfl
    exact (mul_ne_zero (pow_ne_zero k hh'.ne') hd) (by simpa using hz)
  have hzabs : (1 : ℤ) ≤ |z| := by
    have := abs_pos.mpr hz'
    omega
  have hcast : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast hzabs
  simpa [← hz, abs_mul, abs_of_pos (pow_pos hh' k)] using hcast

theorem det_gap {k h : ℕ} (hh : 0 < h)
    (A : Matrix (Fin k) (Fin k) ℝ) (hg : OnGrid h A) (hd : A.det ≠ 0) :
    1 / (h : ℝ)^k ≤ |A.det| := by
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  apply (div_le_iff₀ (pow_pos hh' k)).2
  simpa [mul_comm] using one_le_scaled_abs_det hh A hg hd

/-- Numeric high-accuracy branch with the weaker Hadamard coefficient 4096
in place of the sharper singular-value coefficient in the text. -/
theorem fourfold_budget (h r : ℕ) (hr : 0 < r) {s : ℝ} (hs : 0 ≤ s)
    (hscale : (h : ℝ)^4 * (r : ℝ)^2 * s^3 ≤ 1) :
    (h : ℝ)^(4*r) * ((4 * Real.sqrt ((4*r : ℕ) : ℝ))^(4*r) * (s/20)^(4*r-r)) < 1 := by
  have hw : (4 * Real.sqrt ((4*r : ℕ) : ℝ)) ^ 4 = 4096*(r : ℝ)^2 := by
    push_cast
    rw [show (4 * Real.sqrt (4 * (r : ℝ))) ^ 4 =
        256 * ((Real.sqrt (4 * (r : ℝ))) ^ 2)^2 by ring,
      Real.sq_sqrt (by positivity)]
    ring
  rw [show 4*r-r = 3*r by omega, pow_mul, pow_mul, pow_mul, hw, ← mul_pow, ← mul_pow]
  apply pow_lt_one₀ (by positivity) _ (Nat.ne_of_gt hr)
  calc
    (h : ℝ)^4 * (4096*(r : ℝ)^2 * (s / 20)^3) =
        (64 / 125 : ℝ) * ((h : ℝ)^4 * (r : ℝ)^2 * s^3) := by ring
    _ ≤ 64 / 125 * 1 := by gcongr
    _ < 1 := by norm_num

/-- Finite minor comparison in the actual (entrywise) perturbation model.
No spectral estimate or determinant estimate is an input to the theorem. -/
theorem rank_lt_of_budget {U V : Type*} [Fintype V] (k h r : ℕ) (hh : 0 < h)
    (A B : Matrix U V ℝ) {e : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1)
    (hg : OnGrid h A) (hA : ∀ i j, |A i j| ≤ 1)
    (herr : ∀ i j, |A i j - B i j| ≤ e) (hrank : B.rank ≤ r)
    (hb : (h : ℝ)^k * ((4 * Real.sqrt k)^k * e^(k-r)) < 1) :
    A.rank < k := by
  apply Minors.rank_lt_of_minors_zero
  intro rows cols
  by_contra hdet
  have hl := one_le_scaled_abs_det hh _ (onGrid_submatrix hg rows cols) hdet
  have hu := RankCheck.det_le_of_approx_rank (A.submatrix rows cols) (B.submatrix rows cols)
    he he1 (fun i j ↦ hA _ _) (fun i j ↦ herr _ _) ((B.rank_submatrix_le rows cols).trans hrank)
  exact (not_lt_of_ge (hl.trans (mul_le_mul_of_nonneg_left hu (by positivity)))) hb

/-- A denominator-h matrix in the high-accuracy branch has actual rank < 4r.
The scale condition is the cubed version of s ≤ h^(-4/3) r^(-2/3). -/
theorem rank_lt_four_mul {U V : Type*} [Fintype V] (h r : ℕ) (hh : 0 < h) (hr : 0 < r)
    (A B : Matrix U V ℝ) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hg : OnGrid h A) (hA : ∀ i j, |A i j| ≤ 1)
    (herr : ∀ i j, |A i j - B i j| ≤ s/20) (hrank : B.rank ≤ r)
    (hscale : (h : ℝ)^4 * (r : ℝ)^2 * s^3 ≤ 1) : A.rank < 4*r :=
  rank_lt_of_budget _ _ _ hh A B (by positivity) (by linarith) hg hA herr hrank
    (fourfold_budget h r hr hs hscale)

/-- The cutoff is independent of both matrix dimensions, the matrix,
the denominator, and the approximate rank. Thus one may later take
x = log n while letting every discrete parameter vary with n. -/
theorem eventually_rank_lt_mul_all (c : ℝ) (K : ℕ) (hK : 2 ≤ K) (hc : 2 < (K : ℝ)*c) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ (m n h r : ℕ), 0 < h → 0 < r →
      (h : ℝ)^2 * r ≤ x^(2-c) →
      ∀ A B : Matrix (Fin m) (Fin n) ℝ, OnGrid h A → (∀ i j, |A i j| ≤ 1) →
      (∀ i j, |A i j - B i j| ≤ 1/(20*x)) → B.rank ≤ r → A.rank < K*r := by
  filter_upwards [GridRegime.eventually_grid_budget c K hK hc,
      Filter.eventually_ge_atTop (1 : ℝ)] with x hx h1
  intro m n h r hh hr hscale A B hg hA herr hrank
  refine rank_lt_of_budget _ _ _ hh A B (by positivity) ?_ hg hA herr hrank
    (hx h r hh hr hscale)
  apply (div_le_iff₀ (by positivity)).2
  linarith

end RankCheck.Grid
