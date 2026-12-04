import GapRadLayer

/-! Dimensionless local width and the direct failure-probability
parameterization of the empirical representation theorem. -/
namespace Paper01.GapRad
open Finset
open scoped Classical

variable {L H J V : Type*} [Fintype L] [Fintype H] [DecidableEq H]
  [Fintype J] [Nonempty J]

noncomputable def width (block : L → H) (b : H → ℝ) : ℝ :=
  (∑ h, b h * Real.sqrt (Real.log (2 * (Fintype.card {l // block l = h} : ℝ)))) +
    Real.sqrt (Real.log 2)

theorem signBudget_eq (block : L → H) (b : H → ℝ) (k : ℕ) :
    signBudget block b k = Real.sqrt (2 * (k : ℝ)) * width block b := by
  simp only [signBudget, width, Real.sqrt_mul (show 0 ≤ (2 : ℝ) * k by positivity),
    mul_add, Finset.mul_sum]
  congr 1
  exact sum_congr rfl fun h _ => by ring

/-- Width times an inverse square root, plus the scalar concentration
term, suffices for simultaneous fitting at failure probability exp(-v). -/
theorem local_cover_width (block : L → H) (b : H → ℝ) (hb : ∀ h, 0 ≤ b h)
    (A : L → J → ℝ) (hA : ∀ l j, |A l j| ≤ 1)
    (Y : V → L → ℝ) (hY : ∀ v l, 0 ≤ Y v l) (hYm : ∀ v, (∑ l, Y v l) ≤ 1)
    (hYs : ∀ v h, (∑ l : L with block l = h, Y v l) ≤ b h)
    (p : J → ℝ) (hp : ∀ j, 0 ≤ p j) (h1 : ∑ j, p j = 1)
    (D : ℝ) (hD : 0 ≤ D) (k : ℕ) (hk : 0 < k) (v δ : ℝ) (hv : 0 ≤ v)
    (precision : D * (Real.sqrt (2 / (k : ℝ)) * (2 * width block b + Real.sqrt v)) ≤ δ) :
    (∑ z ∈ univ.filter (fun z : Fin k → J => ¬ Fits
      (fun o j => ∑ l, Y o l * A l j) (fun j => D * p j) δ z), ∏ l, p (z l)) ≤
        Real.exp (-v) := by
  classical
  let u := Real.sqrt (2 / (k : ℝ)) * Real.sqrt v
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hu : 0 ≤ u := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hq : Real.sqrt (2 / (k : ℝ)) * k = Real.sqrt (2 * (k : ℝ)) := by
    apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp
  have err : D * (2 * signBudget block b k / (k : ℝ) + u) ≤ δ := by
    rw [signBudget_eq, ←hq]
    convert precision using 1
    dsimp [u]
    field_simp
  have exp_eq : -(2 * (k : ℝ) * u ^ 2) / 2 ^ 2 = -v := by
    dsimp [u]
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hv]
    field_simp
  have h := local_cover block b hb A hA Y hY hYm hYs p hp h1 D hD k hk u hu
  dsimp only at h
  rw [exp_eq] at h
  apply le_trans _ h
  apply sum_le_sum_of_subset_of_nonneg _ (fun z _ _ => prod_nonneg fun l _ => hp (z l))
  intro z hz
  apply mem_filter.mpr
  refine ⟨mem_univ _, fun good => (mem_filter.mp hz).2 ?_⟩
  intro f hf
  obtain ⟨w, hpw, hm, hfit⟩ := good f hf
  exact ⟨w, hpw, hm, fun o => (hfit o).trans err⟩

#print axioms local_cover_width
end Paper01.GapRad
