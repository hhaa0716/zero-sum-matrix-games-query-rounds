import SingleLog.Parameters
import SingleLog.MeasureProtocol

/-! The compiler instantiated at the exact batch horizon and integer cap
of the single-logarithmic construction. This isolates the outstanding
trajectory obligations in one type. The input, cell and reply types
are the original bounded rational entry-query model. -/
namespace Paper01.SingleLog
open Paper01.Adaptive Paper01.Upper.CausalCompiler
open BinaryReduction.CrossOracleCompiler Finset MeasureTheory Parameters

abbrev EntryBoard (n : ℕ) := (Fin n × Fin n) → ℚ
def legalBoard {n : ℕ} (A : EntryBoard n) : Prop := ∀ c, A c ∈ Set.Icc (0:ℚ) 1

noncomputable section
variable {Ω Answer : Type} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

theorem capped_joint_template (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n T : ℕ} {δ : ℝ} (hn : 0 < n) (hT : 0 < T) (hδ : 0 < δ) (hδ₂ : δ ≤ 2)
    (pay : EntryBoard n → Answer → Prop)
    (cells : Ω → EntryBoard n → ℕ → Finset (Fin n × Fin n))
    (output : Ω → EntryBoard n → Answer)
    (hcausal : ∀ z, Causal (fun _ => True) (plan (cells z)) (output z) (2*T-1))
    (hcorrect : ∀ A, legalBoard A → ∀ z, pay A (output z A))
    (hmean : ∀ A, legalBoard A →
      (∫ z, (Protocol.distinct (cells z) A (2*T-1) : ℝ) ∂μ) ≤ 15*n*compression n T δ) :
    ∃ (ask : Ω → Rule (Fin n × Fin n) ℚ)
      (decode : Ω → Transcript (Fin n × Fin n) ℚ → Answer),
      ∀ A : EntryBoard n, legalBoard A →
        (∀ z, let tr := run (ask z) (fun _ => A) (2*T-1)
              tr.length = 2*T-1 ∧ queryCount tr ≤ cap n T δ) ∧
        (2:ℝ)/3 ≤ μ.real {z | pay A (decode z (run (ask z) (fun _ => A) (2*T-1)))} ∧
        (cap n T δ : ℝ)*δ^2 ≤ 26640*n*T^2*Real.log (2*(n:ℝ)) := by
  let k := 15*n*compression n T δ
  have hd : 0 < compression n T δ := by unfold compression; positivity
  have hk : 0 < k := by dsimp [k]; positivity
  have hexp (A) (h : legalBoard A) :
      (∫ z, (Protocol.distinct (cells z) A (2*T-1) : ℝ) ∂μ) ≤ k := by
    simpa [k] using hmean A h
  obtain ⟨ask, dec, H⟩ := Protocol.performance_of_causal_plan μ pay legalBoard cells output
    0 (2*T-1) k hk hcausal hcorrect hexp
  refine ⟨ask, dec, ?_⟩
  intro A hA
  obtain ⟨path,success⟩ := H A hA
  refine ⟨?_,success,cap_bound hn hT hδ hδ₂⟩
  intro z
  obtain ⟨hr,hpay⟩ := path z
  refine ⟨hr,hpay.trans ?_⟩
  rw [Fintype.card_prod, Fintype.card_fin]
  by_cases h : n ≤ T
  · simpa only [cap, if_pos h] using min_le_left (n*n) (3*k)
  · simp only [cap, if_neg h]
    have hq : 3*k = 45*n*compression n T δ := by dsimp [k]; ring
    rw [hq]

#print axioms capped_joint_template
end
end Paper01.SingleLog
