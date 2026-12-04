import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The empirical net used in §2: iid samples from an actual product law,
with a simultaneous bound over all finitely many observed payoff coordinates. -/

namespace Paper01.SamplingNet
open ProbabilityTheory MeasureTheory Finset
open scoped BigOperators NNReal

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

noncomputable abbrev sampleLaw (k : ℕ) : Measure (Fin k → X) :=
  Measure.pi (fun _ : Fin k => μ)

noncomputable def empirical {k : ℕ} (f : X → ℝ) (ω : Fin k → X) : ℝ :=
  (∑ t, f (ω t)) / (k : ℝ)

theorem coordinate_tail {k : ℕ} (hk : 0 < k) (f : X → ℝ) (hf : Measurable f)
    (lo w ε : ℝ) (hw : 0 < w) (hε : 0 ≤ ε)
    (hb : ∀ x, f x ∈ Set.Icc lo (lo + w)) :
    (sampleLaw μ k).real {ω | ε ≤ |empirical f ω - ∫ x, f x ∂μ|} ≤
      2 * Real.exp (-2 * k * ε^2 / w^2) := by
  classical
  let v := ∫ x, f x ∂μ
  let c : ℝ≥0 := (‖lo + w - lo‖₊ / 2)^2
  let Y (t : Fin k) (ω : Fin k → X) : ℝ := f (ω t) - v
  let Z (ω : Fin k → X) : ℝ := ∑ t, Y t ω
  have hg : HasSubgaussianMGF (fun x => f x - v) c μ :=
    hasSubgaussianMGF_of_mem_Icc hf.aemeasurable (ae_of_all μ hb)
  have hs (t : Fin k) : HasSubgaussianMGF (Y t) c (sampleLaw μ k) := by
    let h := measurePreserving_eval (fun _ : Fin k => μ) t
    exact HasSubgaussianMGF.of_map h.measurable.aemeasurable (by rw [h.map_eq]; exact hg)
  have hi : iIndepFun Y (sampleLaw μ k) :=
    iIndepFun_pi (X := fun _ (x : X) => f x - v)
      (fun _ => (hf.sub_const v).aemeasurable)
  have hsum : HasSubgaussianMGF Z (∑ _t : Fin k, c) (sampleLaw μ k) :=
    HasSubgaussianMGF.sum_of_iIndepFun hi (fun t _ => hs t)
  have kn : (0 : ℝ) < k := by exact_mod_cast hk
  have arg : 0 ≤ (k:ℝ)*ε := mul_nonneg kn.le hε
  have cap : -((k:ℝ)*ε)^2 / (2 * (((∑ _t : Fin k, c) : ℝ≥0) : ℝ)) =
        -2 * k * ε^2 / w^2 := by
    simp [c, Real.norm_eq_abs, abs_of_pos hw]
    field_simp
  have up := hsum.measure_ge_le arg
  have dn := hsum.neg.measure_ge_le arg
  rw [cap] at up dn
  have hz (ω : Fin k → X) : Z ω = (k:ℝ)*(empirical f ω - v) := by
    simp [Z, Y, empirical, Finset.sum_sub_distrib]
    field_simp
  have incl : {ω : Fin k → X | ε ≤ |empirical f ω - v|} ⊆
      {ω | (k:ℝ)*ε ≤ Z ω} ∪ {ω | (k:ℝ)*ε ≤ (-Z) ω} := by
    intro ω hx
    change ε ≤ |empirical f ω - v| at hx
    rcases le_abs.mp hx with h | h
    · apply Or.inl
      change (k:ℝ)*ε ≤ Z ω
      rw [hz]
      exact mul_le_mul_of_nonneg_left h kn.le
    · apply Or.inr
      change (k:ℝ)*ε ≤ -Z ω
      rw [hz, ← mul_neg]
      exact mul_le_mul_of_nonneg_left h kn.le
  exact (measureReal_mono (μ := sampleLaw μ k) incl).trans
    ((measureReal_union_le _ _).trans (by linarith))

theorem uniform_tail {I : Type*} [Fintype I] {k : ℕ} (hk : 0 < k)
    (f : I → X → ℝ) (hf : ∀ i, Measurable (f i))
    (lo w ε : ℝ) (hw : 0 < w) (hε : 0 ≤ ε)
    (hb : ∀ i x, f i x ∈ Set.Icc lo (lo + w)) :
    (sampleLaw μ k).real {ω | ∃ i, ε ≤ |empirical (f i) ω - ∫ x, f i x ∂μ|} ≤
      2 * (Fintype.card I : ℝ) * Real.exp (-2 * k * ε^2 / w^2) := by
  classical
  let event (i : I) := {ω : Fin k → X | ε ≤ |empirical (f i) ω - ∫ x, f i x ∂μ|}
  change (sampleLaw μ k).real {ω | ∃ i, ω ∈ event i} ≤ _
  rw [show {ω | ∃ i, ω ∈ event i} = ⋃ i, event i from by ext; simp]
  apply (measureReal_iUnion_fintype_le event).trans
  calc
    _ ≤ ∑ _i : I, (2 * Real.exp (-2 * k * ε^2 / w^2)) :=
      Finset.sum_le_sum fun i _ => coordinate_tail μ hk (f i) (hf i) lo w ε hw hε (hb i)
    _ = _ := by simp; ring

theorem exists_empirical_net {I : Type*} [Fintype I] {k : ℕ} (hk : 0 < k)
    (f : I → X → ℝ) (hf : ∀ i, Measurable (f i))
    (lo w ε : ℝ) (hw : 0 < w) (hε : 0 ≤ ε)
    (hb : ∀ i x, f i x ∈ Set.Icc lo (lo + w))
    (budget : 2 * (Fintype.card I : ℝ) * Real.exp (-2 * k * ε^2 / w^2) < 1) :
    ∃ ω : Fin k → X, ∀ i, |empirical (f i) ω - ∫ x, f i x ∂μ| < ε := by
  by_contra! h
  have full : {ω : Fin k → X | ∃ i, ε ≤ |empirical (f i) ω - ∫ x, f i x ∂μ|} = Set.univ :=
    Set.eq_univ_of_forall h
  have hb' := (uniform_tail μ hk f hf lo w ε hw hε hb).trans_lt budget
  simp [full] at hb'

/-- A logarithmic sample size suffices for every finite family of observations. -/
theorem exponential_budget {N k : ℕ} (hN : 0 < N) {w ε : ℝ} (hw : 0 < w)
    (budget : w^2 * Real.log (4*N) ≤ 2*k*ε^2) :
    2 * (N:ℝ) * Real.exp (-2*k*ε^2/w^2) < 1 := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hlog : -2*(k:ℝ)*ε^2/w^2 ≤ -Real.log (4*N) := by
    apply (div_le_iff₀ (sq_pos_of_pos hw)).2
    linarith
  have he := Real.exp_le_exp.mpr hlog
  rw [Real.exp_neg, Real.exp_log (by positivity)] at he
  calc
    _ ≤ 2 * (N:ℝ) * (4*N : ℝ)⁻¹ := mul_le_mul_of_nonneg_left he (by positivity)
    _ < 1 := by rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity)]; linarith

/-- High-probability version used when the algorithm actually draws the
samples after fixing its current payoff matrix and strategies. -/
theorem uniform_tail_of_log_budget {I : Type*} [Fintype I] [Nonempty I] {k : ℕ} (hk : 0 < k)
    (f : I → X → ℝ) (hf : ∀ i, Measurable (f i))
    (lo w ε ξ : ℝ) (hw : 0 < w) (hε : 0 ≤ ε) (hξ : 0 < ξ)
    (hb : ∀ i x, f i x ∈ Set.Icc lo (lo + w))
    (budget : w^2 * Real.log (2*(Fintype.card I : ℝ)/ξ) ≤ 2*k*ε^2) :
    (sampleLaw μ k).real {ω | ∃ i, ε ≤ |empirical (f i) ω - ∫ x, f i x ∂μ|} ≤ ξ := by
  apply (uniform_tail μ hk f hf lo w ε hw hε hb).trans
  have hn : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hlog : -2*(k:ℝ)*ε^2/w^2 ≤ -Real.log (2*(Fintype.card I:ℝ)/ξ) := by
    apply (div_le_iff₀ (sq_pos_of_pos hw)).2
    linarith
  have he := Real.exp_le_exp.mpr hlog
  rw [Real.exp_neg, Real.exp_log (by positivity)] at he
  calc
    _ ≤ 2 * (Fintype.card I:ℝ) * (2 * (Fintype.card I:ℝ)/ξ)⁻¹ :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = ξ := by field_simp

/-- The §2 empirical-net statement for arbitrary *real* probability weights,
specialized by choosing interval width one for rows or two for signed tests. -/
theorem finite_weight_net {I A : Type*} [Fintype I] [Nonempty I] [Fintype A]
    (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) (ht : ∑ a, p a = 1)
    (f : I → A → ℝ) (lo w ε : ℝ) (hw : 0 < w) (hε : 0 ≤ ε)
    (hb : ∀ i a, f i a ∈ Set.Icc lo (lo+w)) {k : ℕ} (hk : 0 < k)
    (budget : w^2 * Real.log (4 * (Fintype.card I : ℝ)) ≤ 2*k*ε^2) :
    ∃ ω : Fin k → A, ∀ i,
      |((∑ t, f i (ω t)) / (k:ℝ)) - ∑ a, p a * f i a| < ε := by
  classical
  let : MeasurableSpace A := ⊤
  have : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  let law := PMF.ofFintype (fun a => ENNReal.ofReal (p a))
    (by rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hp a), ht]; simp)
  obtain ⟨ω, hω⟩ := exists_empirical_net law.toMeasure hk f
    (fun _ => measurable_of_finite _) lo w ε hw hε hb
    (exponential_budget Fintype.card_pos hw budget)
  refine ⟨ω, fun i => ?_⟩
  simpa [empirical, PMF.integral_eq_sum, law, ENNReal.toReal_ofReal, hp] using hω i

abbrev Atom (I : Type*) := Option (I × Bool)

def atomScore {I J : Type*} (M : I → J → ℝ) (j : J) : Atom I → ℝ
  | none => 0
  | some (i, true) => M i j
  | some (i, false) => -(M i j)

/-- The signed test net actually used in the column-sampling argument.
There are at most (2 * card I + 1)^k lists of atoms. -/
theorem signed_test_net {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    (M : I → J → ℝ) (hM : ∀ i j, M i j ∈ Set.Icc 0 1)
    (z : I → ℝ) (hz : ∑ i, |z i| ≤ 1)
    (ε : ℝ) (hε : 0 ≤ ε) {k : ℕ} (hk : 0 < k)
    (budget : 4 * Real.log (4 * (Fintype.card J : ℝ)) ≤ 2*k*ε^2) :
    ∃ ω : Fin k → Atom I, ∀ j,
      |((∑ t, atomScore M j (ω t)) / (k:ℝ)) - ∑ i, z i * M i j| < ε := by
  classical
  let p : Atom I → ℝ
    | none => 1 - ∑ i, |z i|
    | some (i, true) => max (z i) 0
    | some (i, false) => max (-z i) 0
  have hp : ∀ a, 0 ≤ p a := by
    intro a
    rcases a with _ | ⟨i, b⟩
    · exact sub_nonneg.mpr hz
    · cases b <;> exact le_max_right _ _
  have abs_z (i : I) : max (z i) 0 + max (-z i) 0 = |z i| := by
    rcases le_total (z i) 0 with h | h
    · simp [h, neg_nonneg.mpr h, abs_of_nonpos h]
    · simp [h, neg_nonpos.mpr h, abs_of_nonneg h]
  have total : ∑ a, p a = 1 := by
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    simp [p, abs_z]
  have bounded (j : J) (a : Atom I) : atomScore M j a ∈ Set.Icc (-1) (-1+2) := by
    rcases a with _ | ⟨i,b⟩
    · norm_num [atomScore]
    · obtain ⟨h0,h1⟩ := hM i j
      cases b <;> simp only [atomScore, Set.mem_Icc] <;> constructor <;> linarith
  have payoff (j : J) : ∑ a, p a * atomScore M j a = ∑ i, z i * M i j := by
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    simp only [p, atomScore, mul_zero, zero_add, Fintype.sum_bool]
    apply Finset.sum_congr rfl
    intro i _
    rcases le_total (z i) 0 with h | h
    · simp [h, neg_nonneg.mpr h]
    · simp [h, neg_nonpos.mpr h]
  obtain ⟨ω, hω⟩ := finite_weight_net p hp total (atomScore M) (-1) 2 ε (by norm_num)
    hε bounded hk (by convert budget using 1; norm_num)
  exact ⟨ω, fun j => (payoff j) ▸ hω j⟩

theorem signed_net_card {I : Type*} [Fintype I] (k : ℕ) :
    Fintype.card (Fin k → Atom I) = (2 * Fintype.card I + 1)^k := by
  simp [Atom, mul_comm]

#print axioms uniform_tail
#print axioms uniform_tail_of_log_budget
#print axioms exists_empirical_net
#print axioms finite_weight_net
#print axioms signed_test_net

end Paper01.SamplingNet
