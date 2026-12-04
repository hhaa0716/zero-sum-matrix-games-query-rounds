import CrossHit
import Mathlib.Probability.Distributions.Uniform
import Mathlib.MeasureTheory.Measure.Prod

/-! Actual private coins in the original measure-theoretic model: two
independent uniformly sampled ordered tapes, with replacement on each axis. -/
namespace BinaryReduction.CrossCoins

open Finset MeasureTheory Paper01.SamplingHit
open scoped Classical
noncomputable section

abbrev Tape (n m : ℕ) := Fin m → Fin n
abbrev Coins (n m : ℕ) := Tape n m × Tape n m

def tapeLaw (n m : ℕ) [NeZero n] : Measure (Tape n m) :=
  (PMF.uniformOfFintype (Tape n m)).toMeasure

instance tapeLaw_probability (n m : ℕ) [NeZero n] : IsProbabilityMeasure (tapeLaw n m) := by
  unfold tapeLaw
  infer_instance

def law (n m : ℕ) [NeZero n] : Measure (Coins n m) := (tapeLaw n m).prod (tapeLaw n m)

instance law_probability (n m : ℕ) [NeZero n] : IsProbabilityMeasure (law n m) := by
  unfold law
  infer_instance

/-- Every ordered sample has the product weight used in the combinatorial hitting bound. -/
theorem tapeLaw_finset {n m : ℕ} [NeZero n] (E : Finset (Tape n m)) :
    (tapeLaw n m).real (E : Set (Tape n m)) =
      ∑ w ∈ E, drawWeight (fun _ : Fin n => 1/(n:ℝ)) w := by
  rw [measureReal_def, tapeLaw, PMF.toMeasure_uniformOfFintype_apply _ E.measurableSet,
    ENNReal.toReal_div]
  simp [Tape, drawWeight, div_eq_mul_inv]

/-- Any actual output event containing all pairs of good seeds succeeds with
at least 2/3 probability, independently for each fixed pair of score tables. -/
theorem success_probability {n k : ℕ} [NeZero n] (R C : CrossHit.Score n k) (b m : ℕ)
    (budget : Real.log (n^k * (n+1) : ℕ) - Real.log (1/6:ℝ) ≤ (m:ℝ)*((b:ℝ)/n))
    (win : Set (Coins n m))
    (sufficient : ∀ r c, r ∉ CrossHit.bad R b m → c ∉ CrossHit.bad C b m → (r,c) ∈ win) :
    (2/3:ℝ) ≤ (law n m).real win := by
  let μ := tapeLaw n m
  let G (D : CrossHit.Score n k) : Set (Tape n m) := (↑(CrossHit.bad D b m) : Set _)ᶜ
  have good (D : CrossHit.Score n k) : 5/6 ≤ μ.real (G D) := by
    have h := CrossHit.bad_probability_le D b m (Nat.pos_of_ne_zero (NeZero.ne n))
      (1/6) (by norm_num) budget
    rw [← tapeLaw_finset] at h
    change 5/6 ≤ (tapeLaw n m).real (↑(CrossHit.bad D b m) : Set _)ᶜ
    rw [measureReal_compl (CrossHit.bad D b m).measurableSet, probReal_univ]
    change (5/6:ℝ) ≤ 1-(tapeLaw n m).real _
    linarith
  have inc : (G R ×ˢ G C) ⊆ win := by
    intro z hz
    exact sufficient z.1 z.2 hz.1 hz.2
  calc
    (2/3:ℝ) ≤ (5/6:ℝ) * (5/6) := by norm_num
    _ ≤ μ.real (G R) * μ.real (G C) :=
      mul_le_mul (good R) (good C) (by norm_num) (measureReal_nonneg)
    _ = (law n m).real (G R ×ˢ G C) := (measureReal_prod_prod ..).symm
    _ ≤ _ := measureReal_mono inc

#print axioms tapeLaw_finset
#print axioms success_probability
end
end BinaryReduction.CrossCoins
