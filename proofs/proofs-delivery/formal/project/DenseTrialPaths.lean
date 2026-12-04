import DenseTrialOutcome
import TrialPaths

/-! One fully adaptive §4 threshold trial as a finite, enumerable set of
paths. Its output reads the concrete stored observations, and its probability
is the product of the uniform initial survey and all subsequent conditional
sampling probabilities. -/
namespace Paper01.Upper.DenseTrialPaths
open Finset DenseStage DenseStageAnswer DenseStageLaw DenseTrialOutcome DensePrefix
open Paper01.InitialRows
open scoped Classical
noncomputable section

variable {n N k K : ℕ} [NeZero n]

abbrev Path (n K N k T : ℕ) := (Fin K → Fin n) × (Fin T → Atom n N k)

def base (n N k : ℕ) [NeZero n] : Tape n N k := ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩

def pathMass (A : Matrix n) (v e a : ℝ) (w : Path n K N k (innerSteps e a)) : ℝ :=
  let B := initialSet K n w.1
  let W := kernel A B v (e/16) (potentialDepth n) (clippingExponent n a)
  surveyWeight n K w.1 * TrialPaths.pathWeight W write 0 (base n N k) w.2

def pathReply (A : Matrix n) (v e a : ℝ) (w : Path n K N k (innerSteps e a)) :=
  let B := initialSet K n w.1
  let h := TrialPaths.leaf write 0 (base n N k) w.2
  answer A B h v (e/16) (potentialDepth n) (innerSteps e a) K

theorem mass_nonneg (A : Matrix n) (v e a : ℝ) (w : Path n K N k (innerSteps e a)) :
    0 ≤ pathMass A v e a w :=
  mul_nonneg (surveyWeight_nonneg _ _) (TrialPaths.nonneg
    (kernel A (initialSet K n w.1) v (e/16) (potentialDepth n) (clippingExponent n a))
    write (kernel_nonneg A (initialSet K n w.1) v (e/16) (potentialDepth n) (clippingExponent n a))
    0 (base n N k) w.2)

theorem mass_total (A : Matrix n) (v e a : ℝ) (K N k : ℕ) :
    ∑ w : Path n K N k (innerSteps e a), pathMass A v e a w = 1 := by
  unfold pathMass
  rw [Fintype.sum_prod_type]
  simp_rw [← mul_sum]
  have ht (w : Fin K → Fin n) :
      ∑ u : Fin (innerSteps e a) → Atom n N k,
        TrialPaths.pathWeight (kernel A (initialSet K n w) v (e/16) (potentialDepth n)
          (clippingExponent n a)) write 0 (base n N k) u = 1 :=
    TrialPaths.total (kernel A (initialSet K n w) v (e/16) (potentialDepth n) (clippingExponent n a))
      write (kernel_total A (initialSet K n w) v (e/16) (potentialDepth n) (clippingExponent n a))
      (innerSteps e a) 0 (base n N k)
  simpa only [ht, mul_one] using surveyWeight_total n K

theorem bad_mass_eq (A : Matrix n) (v e a : ℝ) (K N k : ℕ) :
    ∑ w ∈ univ.filter (fun w : Path n K N k (innerSteps e a) => ¬Sound A v e (pathReply A v e a w)),
      pathMass A v e a w = trialRisk A v e a K (base n N k) := by
  rw [sum_filter, Fintype.sum_prod_type]
  unfold trialRisk
  apply sum_congr rfl
  intro r _
  let B := initialSet K n r
  let W := kernel (N := N) (k := k) A B v (e/16) (potentialDepth n) (clippingExponent n a)
  let fail := bad A B v e a K (N := N) (k := k)
  have h := TrialPaths.event_eq W write fail (innerSteps e a) 0 (base n N k)
  rw [sum_filter] at h
  calc
    _ = ∑ u : Fin (innerSteps e a) → Atom n N k, surveyWeight n K r *
        (if fail (TrialPaths.leaf write 0 (base n N k) u) then
          TrialPaths.pathWeight W write 0 (base n N k) u else 0) := by
      apply sum_congr rfl
      intro u _
      have eqv : (¬Sound A v e (pathReply A v e a (r,u))) ↔
          fail (TrialPaths.leaf write 0 (base n N k) u) := Iff.rfl
      by_cases hb : fail (TrialPaths.leaf write 0 (base n N k) u)
      · rw [if_pos (eqv.mpr hb), if_pos hb]
        rfl
      · rw [if_neg (mt eqv.mp hb), if_neg hb, mul_zero]
    _ = _ := by
      rw [← mul_sum, h]
      rfl

#print axioms bad_mass_eq
end
end Paper01.Upper.DenseTrialPaths
