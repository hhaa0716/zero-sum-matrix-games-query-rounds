import W4Main
import W4Finite
import C5Separation
import Edge2StairRates

namespace Thin
open Batch2 Real BinaryReduction.FrontTwoBatch Finset
open scoped Classical
noncomputable section
variable {n M : ℕ} [NeZero n] {s : ℝ} (P : Param n M s)

open BinaryReduction.WholeWindow Complexity Filter MeasureTheory

theorem finite_upper :
    ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, ∀ [NeZero n], 2≤n → ∀ D s, 0<s → s<1 →
      ∃ R : ℕ, Exact n D s R (min ((n:ℝ)^2) (C*RangeProof.F n s)) ∧
        (R:ℝ) ≤ (10:ℝ)^10/s := batched_finite machine

def Q (n : ℕ) (D : InputClass) (t : BinaryReduction.WholeWindow.Task) (s : ℝ) :=
  optimum unrestricted n D t s

/-- All parameters in the paper statement are external. No algorithmic,
screening, minimax, or reduction witness is an input to the result. -/
theorem theoremOne {s0 α : ℝ} (h0 : 0<s0) (h1 : s0<1/2) (ha : α<1/2) :
    (∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ D s, 0<s → s≤s0 →
      (∀ t, (t = .gap ∨ t = .both) →
        c*(n*paperF n s) ≤ Q n D t s ∧ Q n D t s ≤ (10:ℝ)^17*(n*paperF n s)) ∧
      ∃ R : ℕ, Exact n D s R ((10:ℝ)^17*(n*paperF n s)) ∧ (R:ℝ) ≤ (10:ℝ)^10/s) ∧
    (∀ {K H : ℕ} (hk : 0 < K), K=2*H → 1/(K:ℝ)+s0 < 1/2 →
      ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ h : K≤n, ∀ s : ℝ, 0<s → s≤s0 →
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {q : ℝ},
      Edge2.Advice.Almost (Edge2.Advice.Promised (Edge2.Advice.standard hk h)) μ s q →
      c*(n*paperF n s) ≤ q) ∧
    (∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ D s, (n:ℝ)^(-α) ≤ s → s<1 →
      c*(n/s^2) ≤ Q n D .value s ∧ Q n D .value s ≤ 3000003*(n/s^2)) ∧
    (∀ s : ℝ, 0<s → s<1 → ∀ D,
      (∀ n : ℕ, ∀ [NeZero n], (n:ℝ)/3 ≤ Q n D .value s ∧
        Q n D .value s ≤ 3000003*min ((n:ℝ)^2) (n/s^2)) ∧
      ∀ t, (t = .gap ∨ t = .both) →
        Tendsto (fun n => Q n D t s / Q n D .value s) atTop atTop) ∧
    (∀ s : ℝ, 0<s → s<1/2 →
       ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ D,
       (∀ t, (t = .gap ∨ t = .both) →
         c*(n*log (log n)) ≤ Q n D t s ∧
         Q n D t s ≤ (2*10^17/s^2)*(n*log (log n))) ∧
       ∃ R : ℕ, Exact n D s R ((2*10^17/s^2)*(n*log (log n))) ∧ (R:ℝ) ≤ (10:ℝ)^10/s) := by
  refine ⟨strategies h0 h1,?_,?_,?_,fun _ hs h => fixed_batches hs h⟩
  · intro K H hk he hu
    obtain ⟨c,hc,r⟩ := public_ae.{0} hk he h0 hu
    refine ⟨c,hc,?_⟩
    filter_upwards [r] with n e
    intro h s hs ht Ω me μ prob q y
    rw [←notation_eq]
    exact e h s hs ht μ y
  · obtain ⟨c,hc,r⟩ := value_rate ha
    refine ⟨c,hc,?_⟩
    filter_upwards [r] with n e
    exact e unrestricted standard
  intro s hs ht D
  exact ⟨fun n _ => Complexity.estimate standard hs ht D n,fun _ g =>
    Edge2.Coarse.Stair.ratio s hs ht standard standard D D g⟩

#print axioms theoremOne
#print axioms finite_upper
end
end Thin

