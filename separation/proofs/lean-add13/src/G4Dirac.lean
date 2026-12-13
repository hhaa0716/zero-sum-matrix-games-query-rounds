import G4RealModel

namespace Review.Manuscript.Observed
open Paper01 Paper01.PathCollision Complexity Batch2 Finset MeasureTheory
open scoped Classical
noncomputable section
variable {n : ℕ}

def twoSigns (m : ℝ) : Measure ℝ :=
  ENNReal.ofReal ((1+m)/2) • Measure.dirac (1:ℝ) +
  ENNReal.ofReal ((1-m)/2) • Measure.dirac (-1:ℝ)

theorem atom_int (x p : ℝ) (f : ℝ → ℝ) :
    Integrable f (ENNReal.ofReal p • Measure.dirac x) :=
  (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem twoSigns_int {m : ℝ} (h : |m| ≤ 1) (f : ℝ → ℝ) :
    (∫ a, f a ∂twoSigns m) = ((1+m)/2)*f 1 + ((1-m)/2)*f (-1) := by
  obtain ⟨p,q,_,_⟩ := sign_law (abs_le.mp h).1 (abs_le.mp h).2
  rw [twoSigns,integral_add_measure (atom_int _ _ f) (atom_int _ _ f),
      integral_smul_measure,integral_smul_measure,integral_dirac,integral_dirac,
      ENNReal.toReal_ofReal p,ENNReal.toReal_ofReal q]
  rfl

def signKernel (M : Loss n) (_ : Past n) (c : Cell n) := twoSigns (M c.1 c.2)

theorem valid_sign (M : Loss n) (hm : ∀ i j, |M i j| ≤ 1) : Valid M (signKernel M) := by
  intro h c
  obtain ⟨p,q,z,t⟩ := sign_law (abs_le.mp (hm c.1 c.2)).1 (abs_le.mp (hm c.1 c.2)).2
  unfold signKernel
  refine ⟨⟨?_⟩,?_,?_,?_⟩
  · simp only [twoSigns,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply_of_mem
      (Set.mem_univ _),smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_add p q,z,ENNReal.ofReal_one]
  · rw [twoSigns,ae_add_measure_iff]
    constructor <;> apply Measure.ae_smul_measure <;> simp [ae_dirac_eq]
  · exact (atom_int _ _ _).add_measure (atom_int _ _ _)
  · rw [twoSigns_int (hm c.1 c.2)]
    exact t

theorem diracBridge [NeZero n] (M : Loss n) (hm : ∀ i j, |M i j| ≤ 1) :
    ∃ K, Valid M K ∧ ∀ (alg : Strategy n) (s : ℝ) (b : ℕ) (h : Past n),
      rawScore alg M s K b h = scoreSign alg M s b h := by
  refine ⟨signKernel M,valid_sign M hm,?_⟩
  intro alg s b h
  induction b generalizing h with
  | zero => rfl
  | succ b ih =>
    rw [rawScore,scoreSign]
    apply congrArg (E (move (alg h)))
    funext c
    rw [signKernel,twoSigns_int (hm c.1 c.2)]
    simp only [ih]

#print axioms diracBridge
end
end Review.Manuscript.Observed
