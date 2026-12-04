import AdaptiveTranscript
import CoinAveraging
import Truncation

/-! Pass from a fixed-coin, full-batch budget bound on a finite test family
to a worst-input expected-cost statement with arbitrary private coins. -/

open MeasureTheory Paper01.Adaptive
open HiddenPath.CoinAveraging HiddenPath.Truncation
open scoped Classical

namespace Paper01.RandomTransfer

variable {Cell Answer I Ω : Type*} [Fintype I] [Nonempty I] [MeasurableSpace Ω]

def history (ask : Ω → Rule Cell Answer) (table : I → Cell → Answer)
    (rounds : ℕ) (i : I) (ω : Ω) : Transcript Cell Answer :=
  run (ask ω) (fun _ => table i) rounds

noncomputable def wins (ask : Ω → Rule Cell Answer) (table : I → Cell → Answer)
    (rounds : ℕ) (good : I → Ω → Transcript Cell Answer → Prop) (i : I) : Set Ω :=
  {ω | good i ω (history ask table rounds i ω)}

/-- The success of the full algorithm is at most the bounded-budget upper
bound plus the probability of truncation. Only the original cost and success
events must be measurable. The capped algo is tested on *the same tapes*. -/
theorem average_after_capping (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ask : Ω → Rule Cell Answer) (table : I → Cell → Answer) (rounds : ℕ)
    (good : I → Ω → Transcript Cell Answer → Prop) (q upper : ℝ)
    (mcost : ∀ i, Measurable (fun ω => queryCount (history ask table rounds i ω)))
    (icost : ∀ i, Integrable (fun ω => ((queryCount (history ask table rounds i ω) : ℕ) : ℝ)) μ)
    (expected : ∀ i, (∫ ω, ((queryCount (history ask table rounds i ω) : ℕ) : ℝ) ∂μ) ≤ q)
    (mwin : ∀ i, MeasurableSet (wins ask table rounds good i))
    (correct : ∀ i, (2/3 : ℝ) ≤ μ.real (wins ask table rounds good i))
    (bounded : ∀ ω, ((Finset.univ.filter (fun i : I =>
      good i ω (run (capped (ask ω) ⌈12*q⌉₊) (fun _ => table i) rounds))).card : ℝ)
      ≤ upper * (Fintype.card I : ℝ)) :
    (7/12 : ℝ) ≤ upper := by
  classical
  let cost (i : I) (ω : Ω) := queryCount (history ask table rounds i ω)
  let retain (i : I) := wins ask table rounds good i ∩ {ω | cost i ω ≤ ⌈12*q⌉₊}
  apply uniform_inputs_upper_bound μ retain
  · intro i
    exact (mwin i).inter (measurableSet_le (mcost i) measurable_const)
  · intro i
    exact retained_success μ (cost i) q _ (icost i) (expected i) (correct i)
  · intro ω
    apply le_trans _ (bounded ω)
    unfold successCount
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    obtain ⟨hs,ha⟩ := hi
    have hh := capped_run_eq_when_affordable (ask ω) ⌈12*q⌉₊ (fun _ => table i) rounds ha
    rw [hh]
    exact hs

#print axioms average_after_capping
end Paper01.RandomTransfer
