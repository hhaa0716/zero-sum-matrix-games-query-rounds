import SingleLog.Protocol
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Put the finite-sum compiler into the measure-theoretic performance
convention of the source manuscript. The law is fixed before the input. -/
namespace Paper01.SingleLog.Protocol
open Paper01.Adaptive Paper01.Upper.CausalCompiler
open BinaryReduction.CrossOracleCompiler Finset MeasureTheory
open scoped BigOperators
noncomputable section

variable {Ω Cell Entry Answer : Type} [Fintype Ω] [MeasurableSpace Ω]
  [MeasurableSingletonClass Ω] [Fintype Cell] [DecidableEq Cell]

omit [Fintype Ω] [MeasurableSingletonClass Ω] [Fintype Cell] in
/-- Every tape succeeds in the untruncated protocol, and each input has the
same expected cost as the ideal plan with distinct addresses counted once. -/
theorem zero_error_expected (μ : Measure Ω)
    (pay : (Cell → Entry) → Answer → Prop) (legal : (Cell → Entry) → Prop)
    (cells : Ω → (Cell → Entry) → ℕ → Finset Cell)
    (output : Ω → (Cell → Entry) → Answer) (fallback : Answer) (T : ℕ) (K : ℝ)
    (hcausal : ∀ z, Causal legal (plan (cells z)) (output z) T)
    (hcorrect : ∀ A, legal A → ∀ z, pay A (output z A))
    (hmean : ∀ A, legal A → (∫ z, (distinct (cells z) A T : ℝ) ∂μ) ≤ K) :
    ∃ (ask : Ω → Rule Cell Entry) (decode : Ω → Transcript Cell Entry → Answer),
      ∀ A, legal A →
        (∀ z, let tr := run (ask z) (fun _ => A) T
              tr.length = T ∧ pay A (decode z tr)) ∧
        (∫ z, (queryCount (run (ask z) (fun _ => A) T) : ℝ) ∂μ) ≤ K := by
  obtain ⟨ask, decode, h⟩ := zero_error_compiler legal cells output fallback T hcausal
  refine ⟨ask,decode,?_⟩
  intro A hA
  refine ⟨fun z => ⟨(h A hA z).1, ?_⟩, ?_⟩
  · rw [(h A hA z).2.2]
    exact hcorrect A hA z
  · simpa only [fun z => (h A hA z).2.1] using hmean A hA

private theorem event_mass (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ok : Ω → Bool) :
    Area.mean (fun z => μ.real {z}) (fun z => if ok z then 1 else 0) =
      μ.real {z | ok z = true} := by
  classical
  unfold Area.mean
  calc
    _ = ∑ z ∈ univ.filter (fun w => ok w = true), μ.real {z} := by
      rw [sum_filter]
      exact sum_congr rfl fun z _ => by split <;> simp_all
    _ = _ := by rw [sum_measureReal_singleton]; congr 1; ext; simp

theorem performance_of_causal_plan (μ : Measure Ω) [IsProbabilityMeasure μ]
    (pay : (Cell → Entry) → Answer → Prop) (legal : (Cell → Entry) → Prop)
    (cells : Ω → (Cell → Entry) → ℕ → Finset Cell)
    (output : Ω → (Cell → Entry) → Answer) (defaultEntry : Entry) (T k : ℕ)
    (hk : 0 < k)
    (hcausal : ∀ z, Causal (fun _ => True) (plan (cells z)) (output z) T)
    (hcorrect : ∀ A, legal A → ∀ z, pay A (output z A))
    (hmean : ∀ A, legal A → (∫ z, (distinct (cells z) A T : ℝ) ∂μ) ≤ k) :
    ∃ (ask : Ω → Rule Cell Entry) (decode : Ω → Transcript Cell Entry → Answer),
      ∀ A, legal A →
        (∀ z, let tr := run (ask z) (fun _ => A) T
              tr.length = T ∧ queryCount tr ≤ min (Fintype.card Cell) (3*k)) ∧
        (2:ℝ)/3 ≤ μ.real {z | pay A (decode z (run (ask z) (fun _ => A) T))} := by
  classical
  have norm : ∑ z : Ω, μ.real {z} = 1 := by
    rw [sum_measureReal_singleton]; simp
  have M (A) (hA : legal A) :
      Area.mean (fun z => μ.real {z}) (fun z => (distinct (cells z) A T : ℝ)) ≤ k := by
    have h := hmean A hA
    rw [integral_fintype Integrable.of_finite] at h
    simpa [Area.mean, smul_eq_mul] using h
  obtain ⟨ask,decode,h⟩ := bounded_expected_plan (fun z => μ.real {z}) pay legal cells output
    defaultEntry T k hk (fun z => measureReal_nonneg) norm hcausal hcorrect M
  refine ⟨ask,decode, ?_⟩
  intro A hA
  obtain ⟨path, ok, hm, hg⟩ := h A hA
  refine ⟨path, ?_⟩
  rw [event_mass] at hm
  exact hm.trans (measureReal_mono (fun z hz => hg z hz))

#print axioms performance_of_causal_plan
#print axioms zero_error_expected
end
end Paper01.SingleLog.Protocol
