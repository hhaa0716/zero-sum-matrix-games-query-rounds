import FrontGridProbability
import Mathlib.MeasureTheory.Measure.Prod

/-! Independent private tapes allow a grid selected after stage one. Only the
number of thresholds actually used in stage two enters the failure sum. -/
namespace Paper01.DiagGridProb

open Finset MeasureTheory
open scoped Classical
noncomputable section

variable {Ω₀ Ω₁ : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]

theorem selected_measurable {H : Type*} [Fintype H]
    (choose : Ω₀ → H) (fiber : ∀ h, MeasurableSet {u | choose u = h})
    (E : H → Set Ω₁) (meas : ∀ h, MeasurableSet (E h)) :
    MeasurableSet {z : Ω₀ × Ω₁ | z.2 ∈ E (choose z.1)} := by
  classical
  have eq : {z : Ω₀ × Ω₁ | z.2 ∈ E (choose z.1)} =
      ⋃ h, ({u | choose u = h} ×ˢ E h) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod]
    exact ⟨fun hz => ⟨_, rfl, hz⟩, fun ⟨_, h, hz⟩ => h ▸ hz⟩
  rw [eq]
  exact MeasurableSet.iUnion fun h => (fiber h).prod (meas h)

theorem selected_stat {H Y : Type*} [Fintype H] [MeasurableSpace Y]
    (choose : Ω₀ → H) (fiber : ∀ h, MeasurableSet {u | choose u = h})
    (f : H → Ω₁ → Y) (meas : ∀ h, Measurable (f h)) :
    Measurable (fun z : Ω₀ × Ω₁ => f (choose z.1) z.2) := by
  intro s hs
  exact selected_measurable choose fiber (fun h => f h ⁻¹' s) (fun h => meas h hs)

variable (μ : Measure Ω₀) (ν : Measure Ω₁) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem select_success {H : Type*} [Fintype H]
    (choose : Ω₀ → H) (fiber : ∀ h, MeasurableSet {u | choose u = h})
    (E : Set Ω₀) (F : H → Set Ω₁) (W : Set (Ω₀ × Ω₁))
    (mE : MeasurableSet E) (mF : ∀ h, MeasurableSet (F h))
    {p q : ℝ} (first : 1-p ≤ μ.real E) (second : ∀ h, 1-q ≤ ν.real (F h))
    (pass : ∀ u ∈ E, ∀ v ∈ F (choose u), (u,v) ∈ W) :
    1-p-q ≤ (μ.prod ν).real W := by
  classical
  let G := {z : Ω₀ × Ω₁ | z.2 ∈ F (choose z.1)}
  have mG : MeasurableSet G := selected_measurable choose fiber F mF
  let S (h : H) := {u | choose u = h} ×ˢ (F h)ᶜ
  have cover : Gᶜ ⊆ ⋃ h, S h := fun z hz => Set.mem_iUnion.mpr ⟨choose z.1, rfl, hz⟩
  have sumw : ∑ h, μ.real {u | choose u = h} = 1 := by
    change ∑ h, μ.real (choose ⁻¹' ({h} : Set H)) = 1
    simpa using sum_measureReal_preimage_singleton (μ := μ) (f := choose)
      (univ : Finset H) (fun h _ => fiber h)
  have badG : (μ.prod ν).real Gᶜ ≤ q := by
    calc
      _ ≤ ∑ h, (μ.prod ν).real (S h) :=
        (measureReal_mono cover).trans (measureReal_iUnion_fintype_le _)
      _ ≤ ∑ h, μ.real {u | choose u = h} * q := by
        apply sum_le_sum
        intro h _
        dsimp only [S]
        rw [measureReal_prod_prod]
        apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
        rw [measureReal_compl (mF h), probReal_univ]
        linarith [second h]
      _ = q := by rw [← sum_mul, sumw, one_mul]
  let D := E ×ˢ (Set.univ : Set Ω₁)
  have mD : MeasurableSet D := mE.prod MeasurableSet.univ
  have massD : (μ.prod ν).real D = μ.real E := by simp [D, measureReal_prod_prod]
  have badD : (μ.prod ν).real Dᶜ ≤ p := by
    rw [measureReal_compl mD, probReal_univ, massD]
    linarith
  have good : D ∩ G ⊆ W := fun z hz => pass z.1 hz.1.1 z.2 hz.2
  have bad : (μ.prod ν).real (D∩G)ᶜ ≤ p+q := by
    rw [Set.compl_inter]
    exact (measureReal_union_le _ _).trans (add_le_add badD badG)
  rw [measureReal_compl (mD.inter mG), probReal_univ] at bad
  exact (by linarith : 1-p-q ≤ (μ.prod ν).real (D∩G)).trans (measureReal_mono good)

theorem two_stage {H : Type*} [Fintype H] {g₀ g₁ : ℕ}
    (choose : Ω₀ → H) (fiber : ∀ h, MeasurableSet {u | choose u = h})
    (coarse : Fin g₀ → Set Ω₀) (fine : H → Fin g₁ → Set Ω₁)
    (W : Set (Ω₀ × Ω₁))
    (mc : ∀ i, MeasurableSet (coarse i)) (mf : ∀ h i, MeasurableSet (fine h i))
    {ε₀ ε₁ : ℝ} (hc : ∀ i, 1-ε₀ ≤ μ.real (coarse i))
    (hf : ∀ h i, 1-ε₁ ≤ ν.real (fine h i))
    (alloc : (g₀:ℝ)*ε₀ + (g₁:ℝ)*ε₁ ≤ 1/3)
    (pass : ∀ u, (∀ i, u ∈ coarse i) → ∀ v, (∀ i, v ∈ fine (choose u) i) → (u,v) ∈ W) :
    (2/3 : ℝ) ≤ (μ.prod ν).real W := by
  classical
  let E := {u | ∀ i, u ∈ coarse i}
  let F (h : H) := {v | ∀ i, v ∈ fine h i}
  have mE : MeasurableSet E := by simpa [E, Set.ofPred_forall] using (MeasurableSet.iInter mc)
  have mF (h : H) : MeasurableSet (F h) := by
    simpa [F, Set.ofPred_forall] using (MeasurableSet.iInter (mf h))
  have first : 1-(g₀:ℝ)*ε₀ ≤ μ.real E := by
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
      FrontGridProbability.simultaneous μ coarse (fun _ => ε₀) mc hc
  have second (h : H) : 1-(g₁:ℝ)*ε₁ ≤ ν.real (F h) := by
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
      FrontGridProbability.simultaneous ν (fine h) (fun _ => ε₁) (mf h) (hf h)
  exact (by linarith : (2/3:ℝ) ≤ 1-(g₀:ℝ)*ε₀-(g₁:ℝ)*ε₁).trans
    (select_success μ ν choose fiber E F W mE mF first second pass)

#print axioms two_stage

/-- A finite discrete first tape may supply the entire key. The fine-stage
guarantee is required only on first-stage tapes on which the coarse estimate
is accurate. The certificate event may depend on the entire selected key. -/
theorem finite_coarse [Fintype Ω₀] [MeasurableSingletonClass Ω₀]
    (E : Set Ω₀) (F : Ω₀ → Set Ω₁) (W : Set (Ω₀ × Ω₁))
    (mF : ∀ u ∈ E, MeasurableSet (F u))
    {p q : ℝ} (hq : 0 ≤ q) (first : 1-p ≤ μ.real E)
    (second : ∀ u ∈ E, 1-q ≤ ν.real (F u))
    (pass : ∀ u ∈ E, ∀ v ∈ F u, (u,v) ∈ W) :
    1-p-q ≤ (μ.prod ν).real W := by
  classical
  let F' (u : Ω₀) : Set Ω₁ := if u ∈ E then F u else Set.univ
  have mf' (u : Ω₀) : MeasurableSet (F' u) := by
    by_cases hu : u ∈ E
    · simpa [F', hu] using (mF u hu)
    · simp [F', hu]
  have prob' (u : Ω₀) : 1-q ≤ ν.real (F' u) := by
    by_cases hu : u ∈ E
    · simpa [F', hu] using (second u hu)
    · simp [F', hu, hq]
  apply select_success μ ν id (fun u => by
    change MeasurableSet ({u} : Set Ω₀)
    exact measurableSet_singleton u) E F' W (Set.toFinite E).measurableSet mf' first prob'
  intro u hu v hv
  exact pass u hu v (by simpa [F', hu] using hv)

#print axioms finite_coarse
end
end Paper01.DiagGridProb
