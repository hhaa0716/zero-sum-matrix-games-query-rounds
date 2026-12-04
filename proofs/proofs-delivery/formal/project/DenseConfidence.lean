import StageBudget
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Real

/-! Finite confidence allocation for the grouped sampler in Section 5. The
number of opportunities for failure is counted over the entire rounded
schedule, including intervals reached after either kind of certificate. -/

namespace Paper01.Upper.DenseConfidence
open MeasureTheory StageBudget Finset
noncomputable section

/-- A conservative per-event allocation. Choosing a smaller allowance than
the manuscript's 1/(6N) is convenient and has the same logarithmic order. -/
def xi (C s : ℝ) := s / (6*(C+1))

theorem xi_pos {C s : ℝ} (hc : 0 ≤ C) (hs : 0 < s) : 0 < xi C s :=
  div_pos hs (by linarith)

/-- Constants in the failure logarithm depend only on the fixed schedule
coefficient. In particular, no dependence on n or s enters this constant. -/
theorem confidence_logs {n s C : ℝ} (hn : 1 ≤ n) (hs : 0 < s) (hs1 : s ≤ 1)
    (hC : 0 ≤ C) :
    1 ≤ 2*Real.log (2*n/s) ∧
    Real.log (4*n) ≤ 2*Real.log (2*n/s) ∧
    Real.log (2*n+1) ≤ 2*Real.log (2*n/s) ∧
    -Real.log (xi C s) ≤ (2*Real.log (6*(C+1))+1)*Real.log (2*n/s) := by
  have hn' : 0 < n := by linarith
  have harg : 2*n ≤ 2*n/s := by
    apply (le_div_iff₀ hs).2
    nlinarith [mul_nonneg (show 0 ≤ 2*n by positivity) (sub_nonneg.mpr hs1)]
  have harg2 : (2:ℝ) ≤ 2*n/s := (by linarith : 2 ≤ 2*n).trans harg
  have hlog2 : Real.log 2 ≤ Real.log (2*n/s) := Real.log_le_log (by norm_num) harg2
  have hlogn : Real.log (2*n) ≤ Real.log (2*n/s) := Real.log_le_log (by positivity) harg
  have h1 : 1 ≤ 2*Real.log (2*n/s) := by linarith [Real.log_two_gt_d9]
  have h4 : Real.log (4*n) ≤ 2*Real.log (2*n/s) := by
    rw [show (4:ℝ)*n=2*(2*n) by ring,
        Real.log_mul (by norm_num) (by positivity)]
    linarith
  refine ⟨h1, h4, (Real.log_le_log (by positivity) (by linarith : 2*n+1 ≤ 4*n)).trans h4, ?_⟩
  have h1s : -Real.log s ≤ Real.log (2*n/s) := by
    have h := Real.log_le_log (by positivity : 0 < 1/s)
        ((div_le_div_iff_of_pos_right hs).2 (by linarith : 1 ≤ 2*n))
    simpa only [one_div, Real.log_inv] using h
  have hconst : 0 ≤ Real.log (6*(C+1)) := Real.log_nonneg (by linarith)
  rw [xi, Real.log_div hs.ne' (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h1 hconst]

/-- A single nonnegative scale dominates all logarithms charged to a trial. -/
def normalizedLogs (n s C : ℝ) :=
  (2 + (2*Real.log (6*(C+1))+1))*Real.log (2*n/s)

theorem normalizedLogs_bounds {n s C : ℝ} (hn : 1 ≤ n) (hs : 0 < s) (hs1 : s ≤ 1)
    (hC : 0 ≤ C) :
    1 ≤ normalizedLogs n s C ∧ Real.log (4*n) ≤ normalizedLogs n s C ∧
    Real.log (2*n) ≤ normalizedLogs n s C ∧ Real.log (2*n+1) ≤ normalizedLogs n s C ∧
    Real.log n ≤ normalizedLogs n s C ∧ -Real.log (xi C s) ≤ normalizedLogs n s C := by
  obtain ⟨h1, h4, hplus, hxi⟩ := confidence_logs hn hs hs1 hC
  have ha : 0 ≤ Real.log (2*n/s) := by linarith
  have hc : 0 ≤ Real.log (6*(C+1)) := Real.log_nonneg (by linarith)
  have hb : 2*Real.log (2*n/s) ≤ normalizedLogs n s C := by
    unfold normalizedLogs
    nlinarith [mul_nonneg ha hc]
  have hb' : (2*Real.log (6*(C+1))+1)*Real.log (2*n/s) ≤ normalizedLogs n s C := by
    unfold normalizedLogs
    nlinarith
  have hn' : 0 < n := by linarith
  have h2 : Real.log (2*n) ≤ Real.log (4*n) := Real.log_le_log (by positivity) (by linarith)
  have hsingle : Real.log n ≤ Real.log (4*n) := Real.log_le_log hn' (by linarith)
  exact ⟨h1.trans hb, h4.trans hb, h2.trans (h4.trans hb), hplus.trans hb,
    hsingle.trans (h4.trans hb), hxi.trans hb'⟩

/-- Each inner round samples at most H groups, one batch of clipping columns,
one empirical dual strategy and one independent payoff estimator. -/
def eventCount (H : ℕ) (κ s : ℝ) (hs : 0 < s) : ℕ :=
  ∑ j ∈ range (stages s hs), trialBatches 0 (H+3) κ j

def eventCoefficient (H : ℕ) (κ : ℝ) : ℝ :=
  ((H+3:ℕ):ℝ)*(Real.sqrt κ+1) *
    (Real.sqrt (8/5) / (Real.sqrt (8/5)-1)) * Real.sqrt 8

theorem eventCount_le (H : ℕ) {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s)
    (hs1 : s < 1) :
    (eventCount H κ s hs:ℝ) ≤ eventCoefficient H κ / Real.sqrt s := by
  simpa [eventCount, eventCoefficient] using rounded_batch_bound 0 (H+3) hs hs1 hκ

theorem eventCoefficient_nonneg (H : ℕ) (κ : ℝ) : 0 ≤ eventCoefficient H κ := by
  have hroot : 1 < Real.sqrt (8/5:ℝ) := by
    simpa using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (1:ℝ) < 8/5)
  unfold eventCoefficient
  positivity

/-- The full schedule can be padded by null events after early stopping. -/
theorem event_budget (H : ℕ) {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s) (hs1 : s < 1) :
    (eventCount H κ s hs:ℝ) * xi (eventCoefficient H κ) s ≤ 1/6 := by
  have hc := eventCoefficient_nonneg H κ
  have hr := Real.sqrt_pos.2 hs
  have hr1 : Real.sqrt s ≤ 1 := (Real.sqrt_le_sqrt hs1.le).trans_eq (by simp)
  have hsroot : s ≤ Real.sqrt s := by
    nlinarith [Real.sq_sqrt hs.le, mul_nonneg hr.le (sub_nonneg.mpr hr1)]
  have hN := (le_div_iff₀ hr).mp (eventCount_le H hκ hs hs1)
  have h := mul_le_mul_of_nonneg_left hsroot (show (0:ℝ) ≤ eventCount H κ s hs by positivity)
  unfold xi
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (by linarith)).mpr
  linarith

/-- With these individual bounds, the probability of the simultaneous good
event is at least 5/6. The bad events may overlap and may be first-bad-step
events in an adaptive run; the union bound requires no independence. -/
theorem joint_success {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (H : ℕ)
    {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s) (hs1 : s < 1)
    (bad : Fin (eventCount H κ s hs) → Set Ω) (meas : ∀ i, MeasurableSet (bad i))
    (small : ∀ i, μ.real (bad i) ≤ xi (eventCoefficient H κ) s) :
    (5/6:ℝ) ≤ μ.real (⋃ i, bad i)ᶜ := by
  rw [probReal_compl_eq_one_sub (MeasurableSet.iUnion meas)]
  have h : μ.real (⋃ i, bad i) ≤ 1/6 := calc
    _ ≤ ∑ i, μ.real (bad i) := measureReal_iUnion_fintype_le bad
    _ ≤ ∑ _ : Fin (eventCount H κ s hs), xi (eventCoefficient H κ) s :=
      sum_le_sum (fun i _ => small i)
    _ ≤ _ := by simpa using event_budget H hκ hs hs1
  linarith

#print axioms confidence_logs
#print axioms event_budget
#print axioms joint_success
end
end Paper01.Upper.DenseConfidence
