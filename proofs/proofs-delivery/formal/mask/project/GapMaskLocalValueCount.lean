import AdaptiveTranscript
import CoinAveraging
import Mathlib

/-! One-batch indistinguishability for disjoint exceptional cells. -/
open MeasureTheory
namespace Paper01.GapMaskLocalValueCount
open Adaptive Finset
open scoped Classical
noncomputable section

variable {I C V Ω : Type*} [Fintype I] [MeasurableSpace Ω]

/-- The scalar output computed from the answers to the physical first batch. -/
def Good (ask : Ω → Rule C V) (out : Ω → Transcript C V → ℝ)
    (A : I → C → V) (val : I → ℝ) (η : ℝ) (i : I) : Set Ω :=
  {ω | |out ω (run (ask ω) (fun _ => A i) 1) - val i| ≤ η}

theorem envelope (μ : Measure Ω) [IsProbabilityMeasure μ]
    (key : I ↪ C) (weak strong : I → C → V)
    (off : ∀ i c, c ≠ key i → weak i c = strong i c)
    (v₀ v₁ : I → ℝ) (η : ℝ) (sep : ∀ i, 2*η < v₁ i-v₀ i)
    (ask : Ω → Rule C V) (out : Ω → Transcript C V → ℝ)
    (meas₀ : ∀ i, MeasurableSet (Good ask out weak v₀ η i))
    (meas₁ : ∀ i, MeasurableSet (Good ask out strong v₁ η i))
    (win₀ : ∀ i, (2/3 : ℝ) ≤ μ.real (Good ask out weak v₀ η i))
    (win₁ : ∀ i, (2/3 : ℝ) ≤ μ.real (Good ask out strong v₁ η i))
    (cost : Ω → ℝ) (integrable : Integrable cost μ)
    (charged : ∀ ω, ((ask ω 0 []).length : ℝ) ≤ cost ω) :
    (Fintype.card I : ℝ)/3 ≤ ∫ ω, cost ω ∂μ := by
  classical
  let f (i : I) : Ω → ℝ := (Good ask out weak v₀ η i).indicator 1
  let g (i : I) : Ω → ℝ := (Good ask out strong v₁ η i).indicator 1
  have fint (i : I) : Integrable (f i) μ := (integrable_const _).indicator (meas₀ i)
  have gint (i : I) : Integrable (g i) μ := (integrable_const _).indicator (meas₁ i)
  have bound (ω : Ω) :
      (∑ i, (f i ω + g i ω)) ≤ (Fintype.card I : ℝ) + cost ω := by
    let L := ask ω 0 []
    let S := univ.filter (fun i : I => key i ∈ L)
    have size : S.card ≤ L.length := by
      rw [← card_map key]
      apply le_trans (card_le_card (t := L.toFinset) ?_) (List.toFinset_card_le L)
      intro c hc
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hc
      exact List.mem_toFinset.mpr (mem_filter.mp hi).2
    have pair (i : I) : f i ω + g i ω ≤ 1 + (if i ∈ S then (1:ℝ) else 0) := by
      by_cases h₀ : ω ∈ Good ask out weak v₀ η i
      · by_cases h₁ : ω ∈ Good ask out strong v₁ η i
        · have hit : i ∈ S := by
            by_contra h
            have miss : key i ∉ L := fun hm => h (mem_filter.mpr ⟨mem_univ _,hm⟩)
            have tr : run (ask ω) (fun _ => weak i) 1 = run (ask ω) (fun _ => strong i) 1 := by
              apply run_eq_on_simulated_queries
              intro j hj c hc
              obtain rfl : j=0 := by omega
              apply off
              intro same
              exact miss (same ▸ hc)
            change |out ω (run (ask ω) (fun _ => weak i) 1) - v₀ i| ≤ η at h₀
            change |out ω (run (ask ω) (fun _ => strong i) 1) - v₁ i| ≤ η at h₁
            rw [tr] at h₀
            exact not_correct_for_both (sep i) h₀ h₁
          simp [f,g,Set.indicator_of_mem,h₀,h₁,hit]
        · simp [f,g,h₀,h₁]; split <;> norm_num
      · by_cases h₁ : ω ∈ Good ask out strong v₁ η i <;>
          simp [f,g,h₀,h₁] <;> split <;> norm_num
    calc
      _ ≤ ∑ i, (1 + (if i ∈ S then (1:ℝ) else 0)) := sum_le_sum fun i _ => pair i
      _ = (Fintype.card I : ℝ) + (S.card : ℝ) := by simp [sum_add_distrib]
      _ ≤ (Fintype.card I : ℝ) + cost ω := by
        exact add_le_add_right (le_trans (by exact_mod_cast size) (charged ω)) _
  have integral_bound := integral_mono
    (integrable_finsetSum _ (fun i _ => (fint i).add (gint i)))
    ((integrable_const (Fintype.card I : ℝ)).add integrable) bound
  have point (i : I) : (4/3 : ℝ) ≤ ∫ ω, f i ω + g i ω ∂μ := by
    rw [integral_add (fint i) (gint i)]
    change _ ≤ (∫ ω, (Good ask out weak v₀ η i).indicator 1 ω ∂μ) + _
    rw [integral_indicator_one (meas₀ i)]
    change _ ≤ _ + ∫ ω, (Good ask out strong v₁ η i).indicator 1 ω ∂μ
    rw [integral_indicator_one (meas₁ i)]
    linarith [win₀ i,win₁ i]
  rw [integral_finsetSum _ (fun i _ => (fint i).add (gint i))] at integral_bound
  simp only [Pi.add_apply] at integral_bound
  rw [integral_add (integrable_const (Fintype.card I : ℝ)) integrable, integral_const] at integral_bound
  have lower := sum_le_sum (s := (univ : Finset I)) (fun i _ => point i)
  simp only [sum_const,card_univ,nsmul_eq_mul] at lower
  simp at integral_bound
  linarith

theorem one_batch (μ : Measure Ω) [IsProbabilityMeasure μ]
    (key : I ↪ C) (weak strong : I → C → V)
    (off : ∀ i c, c ≠ key i → weak i c = strong i c)
    (v₀ v₁ : I → ℝ) (η : ℝ) (sep : ∀ i, 2*η < v₁ i-v₀ i)
    (ask : Ω → Rule C V) (out : Ω → Transcript C V → ℝ)
    (meas₀ : ∀ i, MeasurableSet (Good ask out weak v₀ η i))
    (meas₁ : ∀ i, MeasurableSet (Good ask out strong v₁ η i))
    (win₀ : ∀ i, (2/3 : ℝ) ≤ μ.real (Good ask out weak v₀ η i))
    (win₁ : ∀ i, (2/3 : ℝ) ≤ μ.real (Good ask out strong v₁ η i))
    (q : ℝ) (charged : ∀ ω, ((ask ω 0 []).length : ℝ) ≤ q) :
    (Fintype.card I : ℝ)/3 ≤ q := by
  simpa using envelope μ key weak strong off v₀ v₁ η sep ask out meas₀ meas₁ win₀ win₁
    (fun _ => q) (integrable_const q) charged

#print axioms envelope
#print axioms one_batch
end
end Paper01.GapMaskLocalValueCount
