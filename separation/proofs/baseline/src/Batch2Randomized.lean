import Batch2Lower
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace Batch2.Lower
open Finset MeasureTheory
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [Nonempty I] {T : ℕ} [NeZero T]

/-- Any randomized online learner, on an arbitrary probability space,
faces a single fixed sequence. Expectations are Bochner integrals. -/
theorem randomized {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (z : Ω → Fin T → Online.Stream I T → I → ℝ) (hz : ∀ ω, Rule (z ω))
    (hm : ∀ t V i, AEStronglyMeasurable (fun ω => z ω t V i) μ)
    (hn : 2 ≤ Fintype.card I) (hnt : T ≤ Fintype.card I) :
    ∃ V : Online.Stream I T, (∀ t i, V t i ∈ Set.Icc (0:ℝ) 1) ∧
      min (T:ℝ) (resolution (Fintype.card I) T)/512 ≤
        T*(restricted V).w - ∫ ω, ∑ t, E (z ω t V) (V t) ∂μ := by
  let x := fun t V i => ∫ ω, z ω t V i ∂μ
  have int (t : Fin T) (V : Online.Stream I T) (i : I) :
      Integrable (fun ω => z ω t V i) μ := by
    apply (integrable_const (μ:=μ) (1:ℝ)).mono' (hm t V i)
    apply Filter.Eventually.of_forall
    intro ω
    have hp := (hz ω).valid t V
    rw [Real.norm_eq_abs,abs_of_nonneg (hp.1 _)]
    exact (single_le_sum (fun j _ => hp.1 j) (mem_univ i)).trans_eq hp.2
  have rule : Rule x := by
    constructor
    · intro t V
      refine ⟨fun i => integral_nonneg (fun ω => ((hz ω).valid t V).1 i),?_⟩
      unfold x
      rw [← integral_finsetSum _ (fun i _ => int t V i)]
      simp only [fun ω => ((hz ω).valid t V).2]
      simp
    · intro t V W h
      funext i
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω =>
        congrFun ((hz ω).past t V W h) i)
  obtain ⟨V,u,e⟩ := maxlower rule hn hnt
  have int' (t : Fin T) (i : I) : Integrable (fun ω => z ω t V i * V t i) μ :=
    (int t V i).mul_const _
  have total (t : Fin T) : Integrable (fun ω => E (z ω t V) (V t)) μ :=
    integrable_finsetSum _ (fun i _ => int' t i)
  refine ⟨V,u,?_⟩
  rw [integral_finsetSum _ (fun t _ => total t)]
  have same (t : Fin T) : (∫ ω, E (z ω t V) (V t) ∂μ) = E (x t V) (V t) := by
    unfold E x
    rw [integral_finsetSum _ (fun i _ => int' t i)]
    simp only [integral_mul_const]
  simpa only [same] using e

#print axioms randomized
end
end Batch2.Lower

