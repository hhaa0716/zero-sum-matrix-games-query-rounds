import DenseStageLaw
import DenseStageAnswer
import InitialRows

/-! A complete §4 threshold decision, including its initial uniform survey,
adaptive LP-dependent draws, mark cap, early infeasibility branch and final
certificate. This is a probability statement about the concrete decision,
rather than a bound for hypothetical success events. -/
namespace Paper01.Upper.DenseTrialOutcome
open Finset DenseStage DenseStageAnswer DenseStageLaw Paper01.InitialRows Paper01.SamplingHit
open scoped Classical
noncomputable section
variable {n N k : ℕ} [NeZero n]

def innerSteps (e a : ℝ) : ℕ := ⌈Real.sqrt (2*(8/a)/e)⌉₊

def bad (A : Matrix n) (B : Set (Fin n)) (v e a : ℝ) (K : ℕ)
    (tape : Tape n N k) : Prop :=
  ¬Sound A v e (answer A B tape v (e/16) (potentialDepth n) (innerSteps e a) K)

def conditionalRisk (A : Matrix n) (B : Set (Fin n)) (v e a : ℝ) (K : ℕ)
    (base : Tape n N k) : ℝ :=
  chance A B v (e/16) (potentialDepth n) (clippingExponent n a)
    (innerSteps e a) (bad A B v e a K) base

def surveyWeight (n K : ℕ) [NeZero n] (w : Fin K → Fin n) : ℝ :=
  drawWeight (Paper01.RowSampling.uniformWeight (Fin n)) w

theorem surveyWeight_nonneg (K : ℕ) (w : Fin K → Fin n) : 0 ≤ surveyWeight n K w := by
  unfold surveyWeight drawWeight
  exact prod_nonneg fun r _ => by unfold Paper01.RowSampling.uniformWeight; positivity

theorem surveyWeight_total (n K : ℕ) [NeZero n] : ∑ w, surveyWeight n K w = 1 :=
  drawWeight_total _ Paper01.RowSampling.uniform_total _

def trialRisk (A : Matrix n) (v e a : ℝ) (K : ℕ) (base : Tape n N k) : ℝ :=
  ∑ w : Fin K → Fin n, surveyWeight n K w * conditionalRisk A (initialSet K n w) v e a K base

theorem conditional_bound (A : Matrix n) (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (B : Set (Fin n)) (v e a ξ : ℝ) (he : 0 < e) (ha : 0 < a) (hξ : 0 < ξ) (hξ1 : ξ < 1)
    (K : ℕ) (base : Tape n N k) (hg : survey A B v (e/16) K)
    (hN : N = Paper01.DrawCounts.columnDraws n (Paper01.DrawCounts.netSize n (e/16))
      ((2:ℝ)^clippingExponent n a) (e/16) ξ)
    (budget : Real.log (2*(n:ℝ)/ξ) ≤ 2*((k+1:ℕ):ℝ)*(e/16)^2) :
    conditionalRisk A B v e a K base ≤ (innerSteps e a:ℝ)*(3*ξ) := by
  unfold conditionalRisk
  apply trial_event_draws A hA B v (e/16) ξ (potentialDepth n) (clippingExponent n a)
    (innerSteps e a) (by positivity) hξ hξ1 hN budget (bad A B v e a K) base
  intro tape hv hbad
  exact hbad (answer_sound A B tape v e a he ha hA K hg hv)

theorem decision_failure (A : Matrix n) (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (v e a ξ : ℝ) (he : 0 < e) (ha : 0 < a) (hξ : 0 < ξ) (hξ1 : ξ < 1)
    (K : ℕ) (base : Tape n N k)
    (entropy : (Paper01.DrawCounts.netSize n (e/16):ℝ)*Real.log n - Real.log ξ ≤ (K:ℝ)*((K:ℝ)/n))
    (hN : N = Paper01.DrawCounts.columnDraws n (Paper01.DrawCounts.netSize n (e/16))
      ((2:ℝ)^clippingExponent n a) (e/16) ξ)
    (budget : Real.log (2*(n:ℝ)/ξ) ≤ 2*((k+1:ℕ):ℝ)*(e/16)^2) :
    trialRisk A v e a K base ≤ (1 + 3*(innerSteps e a:ℝ))*ξ := by
  let good (w : Fin K → Fin n) := InitialGood A v (e/16) K (initialSet K n w)
  let rem := (innerSteps e a:ℝ)*(3*ξ)
  have hr : 0 ≤ rem := by dsimp [rem]; positivity
  have hevent := initial_good_probability A hA v (e/16) ξ (by positivity) hξ K entropy
  have badsum : ∑ w, (if ¬good w then surveyWeight n K w else 0) ≤ ξ := by
    rw [← sum_filter]
    exact hevent
  calc
    _ ≤ ∑ w, (surveyWeight n K w * rem + if ¬good w then surveyWeight n K w else 0) := by
      apply sum_le_sum
      intro w _
      by_cases hw : good w
      · simp only [hw, not_true_eq_false, if_false, add_zero]
        exact mul_le_mul_of_nonneg_left
          (conditional_bound A hA _ v e a ξ he ha hξ hξ1 K base hw hN budget)
          (surveyWeight_nonneg K w)
      · simp only [hw, not_false_eq_true, if_true]
        have hu : conditionalRisk A (initialSet K n w) v e a K base ≤ 1 :=
          (chance_unit A (initialSet K n w) v (e/16) (potentialDepth n) (clippingExponent n a)
            (innerSteps e a) (bad A (initialSet K n w) v e a K) base).2
        linarith [mul_nonneg (surveyWeight_nonneg K w) hr,
          mul_le_of_le_one_right (surveyWeight_nonneg K w) hu]
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, surveyWeight_total, one_mul]
      dsimp [rem]
      linarith

#print axioms decision_failure
end
end Paper01.Upper.DenseTrialOutcome
