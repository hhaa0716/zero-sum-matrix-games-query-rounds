import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Appendix J.2. Exact strong duality for finitely many capped quadratic
slots, including an attained threshold in the interval used by the algorithm.
We use total (not average) objective and mass; dividing both by the slot count
gives the displayed normalization in the manuscript. -/
namespace RankCheck.Capped

noncomputable section
open scoped BigOperators

def quad (μ z w : ℝ) : ℝ := w * z - μ * w ^ 2 / 2

def weight (μ D z : ℝ) : ℝ := max 0 (min D (z / μ))

def psi (μ D z : ℝ) : ℝ := quad μ z (weight μ D z)

theorem weight_mem {μ D z : ℝ} (hD : 0 ≤ D) :
    weight μ D z ∈ Set.Icc 0 D :=
  ⟨le_max_left _ _, max_le hD (min_le_left _ _)⟩

theorem quad_le_psi {μ D : ℝ} (hμ : 0 < μ) (hD : 0 ≤ D)
    {w : ℝ} (hw : w ∈ Set.Icc 0 D) (z : ℝ) : quad μ z w ≤ psi μ D z := by
  let t := weight μ D z
  have hsign : (w-t)*(z-μ*t) ≤ 0 := by
    by_cases h : z ≤ 0
    · have hd : z/μ ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hμ.le
      have ht : t = 0 := max_eq_left ((min_le_right _ _).trans hd)
      rw [ht]
      simpa using mul_nonpos_of_nonneg_of_nonpos hw.1 h
    by_cases hu : D ≤ z/μ
    · have ht : t = D := by simp [t, weight, min_eq_left hu, max_eq_right hD]
      rw [ht]; apply mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hw.2)
      linarith [(le_div_iff₀ hμ).mp hu]
    · have ht : t = z/μ := by
        simp [t, weight, min_eq_right (le_of_not_ge hu),
          max_eq_right (div_nonneg (le_of_lt (not_le.mp h)) hμ.le)]
      rw [ht]; field_simp; nlinarith
  have hsq := mul_nonneg hμ.le (sq_nonneg (w-t))
  change quad μ z w ≤ quad μ z t
  unfold quad
  nlinarith

private theorem one_sided_lip {μ D : ℝ} (hμ : 0<μ) (hD : 0≤D) (x y : ℝ) :
    psi μ D x - psi μ D y ≤ D*|x-y| := by
  have hw := weight_mem (μ:=μ) (z:=x) hD
  have hy := quad_le_psi hμ hD hw y
  have hb := (mul_le_mul_of_nonneg_left (le_abs_self (x-y)) hw.1).trans
    (mul_le_mul_of_nonneg_right hw.2 (abs_nonneg (x-y)))
  change quad μ x (weight μ D x) - psi μ D y ≤ _
  unfold quad at *
  linarith

theorem psi_lip {μ D : ℝ} (hμ : 0 < μ) (hD : 0 ≤ D) (x y : ℝ) :
    |psi μ D x - psi μ D y| ≤ D*|x-y| := by
  have h₁ := one_sided_lip hμ hD x y
  have h₂ := one_sided_lip hμ hD y x
  rw [abs_sub_comm y x] at h₂
  exact abs_le.mpr ⟨by linarith, h₁⟩

/-- The sampled difference has range bounded by D times the tail
perturbation and is Lipschitz in the base coordinate with constant 2D. -/
theorem increment_bounds {μ D : ℝ} (hμ : 0<μ) (hD : 0≤D) (x y h : ℝ) :
    |psi μ D (x+h) - psi μ D x| ≤ D*|h| ∧
    |(psi μ D (x+h) - psi μ D x) - (psi μ D (y+h) - psi μ D y)| ≤ 2*D*|x-y| := by
  constructor
  · simpa using psi_lip hμ hD (x+h) x
  · have h₁ := psi_lip hμ hD (x+h) (y+h)
    have h₂ := psi_lip hμ hD x y
    rw [show x+h-(y+h)=x-y by ring] at h₁
    rw [show psi μ D (x+h)-psi μ D x-(psi μ D (y+h)-psi μ D y) =
      (psi μ D (x+h)-psi μ D (y+h))-(psi μ D x-psi μ D y) by ring]
    exact (abs_sub _ _).trans (by linarith)

variable {ι : Type*} [Fintype ι]

def dual (μ D s : ℝ) (z : ι → ℝ) (a : ℝ) : ℝ :=
  s*a + ∑ i, psi μ D (z i-a)

theorem primal_le_dual {μ D s : ℝ} (hμ : 0<μ) (hD : 0≤D)
    (z w : ι → ℝ) (hw : ∀ i, w i ∈ Set.Icc 0 D)
    (hm : ∑ i, w i = s) (a : ℝ) :
    ∑ i, quad μ (z i) (w i) ≤ dual μ D s z a := by
  calc
    ∑ i, quad μ (z i) (w i) =
        ∑ i, (w i*a + quad μ (z i-a) (w i)) := by
      apply Finset.sum_congr rfl; intro i _; unfold quad; ring
    _ ≤ ∑ i, (w i*a + psi μ D (z i-a)) := by
      exact Finset.sum_le_sum fun i _ => add_le_add_right
        (quad_le_psi hμ hD (hw i) _) _
    _ = dual μ D s z a := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hm, dual]

theorem exists_threshold {μ D s : ℝ} (hμ : 0<μ) (hD : 0≤D)
    (hscale : μ*D ≤ 1) (z : ι → ℝ) (hz : ∀ i, z i ∈ Set.Icc (-2) 2)
    (hs : s ∈ Set.Icc 0 ((Fintype.card ι : ℝ)*D)) :
    ∃ a ∈ Set.Icc (-3:ℝ) 3, ∑ i, weight μ D (z i-a) = s := by
  let mass := fun (a : ℝ) => ∑ i, weight μ D (z i-a)
  have hc : Continuous mass := by unfold mass weight; fun_prop
  have hhi : mass 3 = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply max_eq_left
    apply (min_le_right _ _).trans
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [(hz i).2]) hμ.le
  have hlo : mass (-3) = (Fintype.card ι : ℝ)*D := by
    calc
      _ = ∑ _i : ι, D := by
        apply Finset.sum_congr rfl; intro i _
        have h : D ≤ (z i- -3)/μ := (le_div_iff₀ hμ).mpr (by linarith [(hz i).1])
        exact (show max 0 (min D ((z i - -3)/μ)) = D by rw [min_eq_left h, max_eq_right hD])
      _ = _ := by simp
  exact intermediate_value_Icc' (by norm_num : (-3:ℝ) ≤ 3) hc.continuousOn
    (by simpa only [hhi, hlo] using hs)

/-- Both sides of the constrained primal/dual optimization are attained.
The upper inequality holds for *every* feasible primal and the lower
inequality against *every* real threshold, including thresholds outside
the compact interval. -/
theorem capped_duality {μ D s : ℝ} (hμ : 0<μ) (hD : 0≤D) (hscale : μ*D≤1)
    (z : ι → ℝ) (hz : ∀ i, z i ∈ Set.Icc (-2) 2)
    (hs : s ∈ Set.Icc 0 ((Fintype.card ι : ℝ)*D)) :
    ∃ a ∈ Set.Icc (-3:ℝ) 3, ∃ w : ι → ℝ,
      (∀ i, w i = weight μ D (z i-a)) ∧ (∀ i, w i ∈ Set.Icc 0 D) ∧
      (∑ i, w i = s) ∧ (∑ i, quad μ (z i) (w i) = dual μ D s z a) ∧
      (∀ w' : ι → ℝ, (∀ i, w' i ∈ Set.Icc 0 D) → (∑ i, w' i = s) →
        ∑ i, quad μ (z i) (w' i) ≤ dual μ D s z a) ∧
      (∀ b : ℝ, dual μ D s z a ≤ dual μ D s z b) := by
  obtain ⟨a, ha, hm⟩ := exists_threshold hμ hD hscale z hz hs
  let w := fun i => weight μ D (z i-a)
  have hw : ∀ i, w i ∈ Set.Icc 0 D := fun _ => weight_mem hD
  have eqv : ∑ i, quad μ (z i) (w i) = dual μ D s z a := by
    change _ = s*a + ∑ i, quad μ (z i-a) (w i)
    rw [← hm, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; change _ = w i*a + _
    unfold quad; ring
  exact ⟨a, ha, w, fun _ => rfl, hw, hm, eqv,
    fun w' hw' hm' => primal_le_dual hμ hD z w' hw' hm' a,
    fun b => eqv ▸ primal_le_dual hμ hD z w hw hm b⟩

end
end RankCheck.Capped
