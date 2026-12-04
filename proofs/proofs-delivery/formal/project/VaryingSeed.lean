import VaryingTree
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Real

/-! Realize a finite, history-dependent tree on a fixed product of seeds with a stage-dependent finite alphabet.
No measurable structure on the state type is needed. At each node only
the finitely many possible sampling outcomes have to be measurable. -/

namespace Paper01.Upper.VaryingSeed

open MeasureTheory
open scoped Classical
noncomputable section

variable {X Z : Type*} {S : ℕ → Type*} [MeasurableSpace Z] [∀ j, Fintype (S j)]

def run (sample : (t : ℕ) → X → Z → S t) (step : (t : ℕ) → X → S t → X) :
    (k : ℕ) → ℕ → X → (Fin k → Z) → X
  | 0, _, x, _ => x
  | k+1, t, x, ω =>
    run sample step k (t+1) (step t x (sample t x (ω 0))) (fun j => ω j.succ)

/-- Exact law of the event on the algorithm's private tape, including
success at a stopping state that has been padded to k rounds. -/
theorem event_law (P : Measure Z) [IsProbabilityMeasure P]
    (weight : (t : ℕ) → X → S t → ℝ) (sample : (t : ℕ) → X → Z → S t) (step : (t : ℕ) → X → S t → X)
    (event : X → Prop) (atomMeas : ∀ t x a, MeasurableSet {z | sample t x z = a})
    (atomLaw : ∀ t x a, P.real {z | sample t x z = a} = weight t x a)
    (k t : ℕ) (x : X) :
    MeasurableSet {ω | event (run sample step k t x ω)} ∧
      (Measure.pi (fun _ : Fin k => P)).real {ω | event (run sample step k t x ω)} =
        VaryingTree.probability weight step event k t x := by
  classical
  induction k generalizing t x with
  | zero => by_cases h : event x <;> simp [run, VaryingTree.probability, h]
  | succ k ih =>
    let G (a : S t) := {z | sample t x z = a}
    let U (a : S t) := {ω | event (run sample step k (t+1) (step t x a) ω)}
    let D (a : S t) := G a ×ˢ U a
    let split := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => Z) 0
    have split_apply (ω : Fin (k+1) → Z) :
        split ω = (ω 0, fun j : Fin k => ω j.succ) := by
      apply Prod.ext
      · rfl
      · funext j
        change ω ((0 : Fin (k+1)).succAbove j) = ω j.succ
        simp
    have hset : {ω | event (run sample step (k+1) t x ω)} = split ⁻¹' (⋃ a, D a) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, split_apply, Set.mem_iUnion, D, Set.mem_prod,
        G, U, run]
      exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨a, ha, h⟩ => by simpa only [ha] using h⟩
    have hd (a : S t) : MeasurableSet (D a) :=
      (atomMeas t x a).prod (ih (t+1) (step t x a)).1
    have hdis : Pairwise (fun a b => Disjoint (D a) (D b)) := by
      intro a b hab
      exact Set.disjoint_left.mpr fun z ha hb => hab (ha.1.symm.trans hb.1)
    have hu : MeasurableSet (⋃ a, D a) := MeasurableSet.iUnion hd
    have hp := measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => P) 0
    rw [hset]
    refine ⟨split.measurable hu, ?_⟩
    change ((Measure.pi (fun _ : Fin (k+1) => P)) (split ⁻¹' (⋃ a, D a))).toReal =
      VaryingTree.probability weight step event (k+1) t x
    rw [hp.measure_preimage hu.nullMeasurableSet]
    change (P.prod (Measure.pi fun _ : Fin k => P)).real (⋃ a, D a) =
      ∑ a, weight t x a * VaryingTree.probability weight step event k (t+1) (step t x a)
    rw [measureReal_iUnion_fintype hdis hd]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← atomLaw t x a, ← (ih (t+1) (step t x a)).2]
    simp only [D, G, U, Measure.real, Measure.prod_prod, ENNReal.toReal_mul]

#print axioms event_law
end
end Paper01.Upper.VaryingSeed
