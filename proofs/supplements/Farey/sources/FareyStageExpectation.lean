import FareyStageRun
import FareyDyadic

/-! Expected duration of the implemented history-only stopping rule. Each
coordinate is a fresh, possibly differently distributed, finite private
tape. The first stage fine enough to identify the input may depend on the
input in the analysis and is not a parameter of the algorithm. -/

namespace Paper01.FareyStageExpectation
open MeasureTheory Finset FareyStageRun
open scoped Classical
noncomputable section

variable {k : ℕ} {Ω : Fin k → Type*} [∀ i, MeasurableSpace (Ω i)]

private def survivors (cut j : Fin k) (good : (i : Fin k) → Set (Ω i)) :
    Set ((i : Fin k) → Ω i) :=
  ((Ico cut j : Finset (Fin k)) : Set (Fin k)).pi (fun i => (good i)ᶜ)

private theorem mass_bound (μ : (i : Fin k) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (cut j : Fin k) (good : (i : Fin k) → Set (Ω i))
    (hm : ∀ i, MeasurableSet (good i)) (hp : ∀ i, cut ≤ i → 5/6 ≤ (μ i).real (good i)) :
    (Measure.pi μ).real (survivors cut j good) ≤ (1/6 : ℝ)^((j:ℕ)-(cut:ℕ)) := by
  calc
    _ = ∏ i ∈ Ico cut j, (μ i).real (good i)ᶜ := by
      simp only [survivors, Measure.real, Measure.pi_pi_finset, ENNReal.toReal_prod]
    _ ≤ ∏ _ ∈ Ico cut j, (1/6 : ℝ) := by
      refine prod_le_prod (fun _ _ => measureReal_nonneg) (fun i hi => ?_)
      rw [measureReal_compl (hm i), probReal_univ]
      linarith [hp i (mem_Ico.mp hi).1]
    _ = _ := by simp

private theorem sum_bound (k c : ℕ) (hc : c ≤ k) (B : ℝ) (hB : 0 ≤ B) :
    (∑ j ∈ range k, (1/6 : ℝ)^(j-c) * (B * (2:ℝ)^j))
      ≤ (∑ j ∈ range c, B*(2:ℝ)^j) + 3/2*(B*(2:ℝ)^c) := by
  let e := k-c
  have hkc : k = c+e := by dsimp [e]; omega
  have pre : (∑ j ∈ range c, (1/6 : ℝ)^(j-c) * (B * 2^j))
      = ∑ j ∈ range c, B * 2^j := by
    refine sum_congr rfl (fun j hj => ?_)
    simp [Nat.sub_eq_zero_of_le (mem_range.mp hj).le]
  have tailTerm (j : ℕ) :
      (1/6 : ℝ)^(c+j-c) * (B * 2^(c+j)) = (B*2^c)*(1/3)^j := by
    rw [Nat.add_sub_cancel_left,pow_add]
    calc
      (1/6 : ℝ)^j * (B * (2^c*2^j)) = (B*2^c)*((1/6)^j * 2^j) := by ring
      _ = _ := by rw [←mul_pow]; norm_num
  rw [hkc, sum_range_add, pre]
  simp_rw [tailTerm]
  apply add_le_add_right
  rw [←mul_sum, FareyDyadic.geometric_tail]
  have hn := mul_nonneg (mul_nonneg hB (show (0:ℝ) ≤ 2^c by positivity))
    (show (0:ℝ) ≤ (1/3:ℝ)^e by positivity)
  linarith only [hn]

variable {Cell Answer V : Type*} [∀ i, Finite (Ω i)] [∀ i, MeasurableSingletonClass (Ω i)]

/-- On each fixed input the observation-based stop time has this expected
duration. Before the cutoff all durations are charged in full. Afterwards
a run reaches stage j only if all qualifying stages strictly before j failed. -/
theorem expected_wait (μ : (i : Fin k) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (stage : (i : Fin k) → Ω i → Stage Cell Answer V) (A : Cell → Answer)
    (cut : Fin k) (B : ℝ) (hB : 0 ≤ B)
    (cap : ∀ i z, ((stage i z).rounds : ℝ) ≤ B*2^(i:ℕ))
    (good : (i : Fin k) → Set (Ω i)) (hp : ∀ i, cut ≤ i → 5/6 ≤ (μ i).real (good i))
    (cert : ∀ i, cut ≤ i → ∀ z ∈ good i,
      ((stage i z).cert (localRun (stage i z) A)).isSome = true) :
    (∫ z, (wait A (List.ofFn (fun i => stage i (z i))) : ℝ) ∂Measure.pi μ) ≤
      (∑ j ∈ range (cut:ℕ), B*2^j) + 3/2*(B*2^(cut:ℕ)) := by
  let fee (j : Fin k) (z : (i : Fin k) → Ω i) : ℝ :=
    (stageCharge (fun i => stage i (z i)) A Stage.rounds j : ℝ)
  have hfee (j : Fin k) : Integrable (fee j) (Measure.pi μ) := Integrable.of_finite
  have stopEq (z : (i : Fin k) → Ω i) :
      (wait A (List.ofFn (fun i => stage i (z i))) : ℝ) = ∑ j, fee j z := by
    rw [wait, reached_ofFn, Nat.cast_sum]
  have hm (i : Fin k) : MeasurableSet (good i) := (good i).toFinite.measurableSet
  have bound (j : Fin k) :
      (∫ z, fee j z ∂Measure.pi μ) ≤ (1/6 : ℝ)^((j:ℕ)-(cut:ℕ)) * (B*2^(j:ℕ)) := by
    let S := survivors cut j good
    let G := S.indicator (fun _ => B*2^(j:ℕ))
    have measS : MeasurableSet S := S.toFinite.measurableSet
    have hG : Integrable G (Measure.pi μ) := Integrable.of_finite
    have dom (z : (i : Fin k) → Ω i) : fee j z ≤ G z := by
      by_cases hz : z ∈ S
      · rw [show G z = B*2^(j:ℕ) from Set.indicator_of_mem hz _]
        exact (Nat.cast_le.mpr (stageCharge_le _ _ _ _)).trans (cap j _)
      · rw [show G z = 0 from Set.indicator_of_notMem hz _]
        simp only [S, survivors, Set.mem_pi, Finset.mem_coe, mem_Ico,
          Set.mem_compl_iff, not_forall, not_not] at hz
        obtain ⟨i, hi, goodi⟩ := hz
        have zero := stageCharge_zero_after_cert (fun i => stage i (z i)) A Stage.rounds
          hi.2 (cert i hi.1 _ goodi)
        simp [fee, zero]
    calc
      _ ≤ ∫ z, G z ∂Measure.pi μ := integral_mono (hfee j) hG dom
      _ = (Measure.pi μ).real S * (B*2^(j:ℕ)) := by
        dsimp only [G]
        rw [integral_indicator_const _ measS, smul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mass_bound μ cut j good hm hp) (by positivity)
  simp_rw [stopEq]
  rw [integral_finsetSum _ (fun j _ => hfee j)]
  exact (sum_le_sum (fun j _ => bound j)).trans (by
    simpa only [Fin.sum_univ_eq_sum_range (fun j => (1/6:ℝ)^(j-(cut:ℕ))*(B*2^j))] using
      sum_bound k cut cut.isLt.le B hB)

#print axioms expected_wait
end
end Paper01.FareyStageExpectation
