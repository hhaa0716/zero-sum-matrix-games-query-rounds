import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic

/-! A finite weighted sample is independent across draws, while all payoff
coordinates may depend on the same draws.  The bounds apply at any fixed
first-batch transcript and to either sign of the real parameter. -/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace Paper01.GapNoiseEmpirical

variable {α : Type*} [Fintype α]

/-- Hoeffding's lemma for explicit finite probability weights. -/
theorem single (w v : α → ℝ) (hw : ∀ a, 0 ≤ w a) (hws : ∑ a, w a = 1)
    (hv : ∀ a, v a ∈ Set.Icc (0 : ℝ) 1) (u : ℝ) :
    ∑ a, w a * Real.exp (u * (v a - ∑ j, w j * v j)) ≤ Real.exp (u ^ 2 / 8) := by
  classical
  let : MeasurableSpace α := ⊤
  have : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  let p : PMF α := PMF.ofFintype (fun a => ENNReal.ofReal (w a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hw a), hws, ENNReal.ofReal_one])
  have weight (a : α) : (p a).toReal = w a := by
    simp [p, ENNReal.toReal_ofReal (hw a)]
  have integral_eq (f : α → ℝ) : ∫ a, f a ∂p.toMeasure = ∑ a, w a * f a := by
    simp [PMF.integral_eq_sum, weight]
  have hvm : Measurable v := fun _ _ => trivial
  have hm : AEMeasurable v p.toMeasure := hvm.aemeasurable
  have h := (hasSubgaussianMGF_of_mem_Icc hm (ae_of_all _ hv)).mgf_le u
  rw [mgf, integral_eq, integral_eq] at h
  convert h using 2
  norm_num
  ring

/-- Independent sampling gives product weights on actual tuples of labels. -/
theorem iid (w v : α → ℝ) (hw : ∀ a, 0 ≤ w a) (hws : ∑ a, w a = 1)
    (hv : ∀ a, v a ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) (hk : 0 < k) (u : ℝ) :
    ∑ a : Fin k → α, (∏ j, w (a j)) * Real.exp
      (u * ((∑ j, v (a j)) / k - ∑ b, w b * v b)) ≤ Real.exp (u ^ 2 / (8 * k)) := by
  classical
  let m := ∑ b, w b * v b
  let t := u / k
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have split (a : Fin k → α) :
      u * ((∑ j, v (a j)) / k - m) = ∑ j, t * (v (a j) - m) := by
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, t]
    field_simp
  change ∑ a : Fin k → α, (∏ j, w (a j)) * Real.exp
    (u * ((∑ j, v (a j)) / k - m)) ≤ _
  calc
    _ = ∑ a : Fin k → α, ∏ j, (w (a j) * Real.exp (t * (v (a j) - m))) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [split, Real.exp_sum, Finset.prod_mul_distrib]
    _ = (∑ j, w j * Real.exp (t * (v j - m))) ^ k := by
      rw [← Fintype.prod_sum (fun (_ : Fin k) (j : α) => w j * Real.exp (t * (v j - m)))]
      simp
    _ ≤ (Real.exp (t ^ 2 / 8)) ^ k := by
      apply pow_le_pow_left₀ _ (single w v hw hws hv t)
      exact Finset.sum_nonneg fun a _ => mul_nonneg (hw a) (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_nat_mul]
      congr 1
      dsimp [t]
      field_simp

/-- Product weights used by the estimate form a probability distribution. -/
theorem mass (w : α → ℝ) (hws : ∑ a, w a = 1) (k : ℕ) :
    ∑ a : Fin k → α, ∏ i, w (a i) = 1 := by
  classical
  rw [← Fintype.prod_sum (fun (_ : Fin k) a => w a)]
  simp [hws]

/-- The same tuple law controls both signs, without requiring any independence
of payoff coordinates (distinct coordinates can use identical tuples). -/
theorem signed (w v : α → ℝ) (hw : ∀ a, 0 ≤ w a) (hws : ∑ a, w a = 1)
    (hv : ∀ a, v a ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) (hk : 0 < k) (u : ℝ) :
    let err (a : Fin k → α) := (∑ j, v (a j)) / k - ∑ j, w j * v j
    let pr (a : Fin k → α) := ∏ j, w (a j)
    (∑ a, pr a * Real.exp (u * err a) ≤ Real.exp (u ^ 2 / (8 * k))) ∧
    (∑ a, pr a * Real.exp (-(u * err a)) ≤ Real.exp (u ^ 2 / (8 * k))) := by
  dsimp only
  constructor
  · exact iid w v hw hws hv k hk u
  · simpa only [neg_mul, neg_sq] using (iid w v hw hws hv k hk (-u))

end Paper01.GapNoiseEmpirical

#print axioms Paper01.GapNoiseEmpirical.signed
