import SingleLog.CumulativeScan
import SingleLog.MeasureProtocol

/-! The distinct entries of the corrected cumulative scan, integrated over
the finite private tape. The two marginal moments refer to the original
violator sets, and the exceptional event is tested on the original run. -/
namespace Paper01.SingleLog.ScanCostMeasure

open Finset MeasureTheory RectangleRun CumulativeScan
noncomputable section

variable {n T K : ℕ} {W Y Ω : Type} [Fintype Ω] [MeasurableSpace Ω]
  [MeasurableSingletonClass Ω]

/-- Expected cost in the original finite-measure model. The corrected
selector may differ from the original one in every stage after a trigger. -/
theorem corrected_performance (μ : Measure Ω) [IsProbabilityMeasure μ] (t d : ℕ)
    (F : Ω → Local n T K (RectangleMean.seedSize n d) W Y)
    (g : Ω → State n T W → Table n → Moves n K W)
    (test : Ω → State n T W → Table n → Prop) (A : Table n)
    (hn : 0<n) (hd : 0<d) (hKt : K*t≤d)
    (same : ∀ w s M, ¬test w s M → g w s M = (F w).select s M)
    (rMoment : Area.mean (fun w => μ.real {w})
      (fun w => (((F w).algorithm.stage A t).rowViol.card:ℝ)^2) ≤ 2*n*d)
    (cMoment : Area.mean (fun w => μ.real {w})
      (fun w => (((F w).algorithm.stage A t).colViol.card:ℝ)^2) ≤ 2*n*d)
    [∀ w, Decidable ((F w).algorithm.triggered (test w) A t)]
    (rare : Area.mean (fun w => μ.real {w})
      (fun w => if (F w).algorithm.triggered (test w) A t then 1 else 0) ≤
          1/(8*(2*(n:ℝ))^3)) :
    (∫ w, (Protocol.distinct ((F w).algorithm.withCompute (g w)).batch A (2*t+1) : ℝ) ∂μ) ≤
        15*n*d ∧
      (2:ℝ)/3 ≤ μ.real {w | Protocol.distinct ((F w).algorithm.withCompute (g w)).batch
        A (2*t+1) ≤ min (n*n) (45*n*d)} := by
  classical
  have total : ∑ w : Ω, μ.real {w} = 1 := by
    rw [sum_measureReal_singleton]; simp
  obtain ⟨cost, mass⟩ := Local.corrected_paid (fun w => μ.real {w}) t d F g test A hn hd hKt
    (fun _ => measureReal_nonneg) total same rMoment cMoment rare
  constructor
  · rw [integral_fintype Integrable.of_finite]
    simpa only [Area.mean, RectangleMean.paid_eq_distinct, smul_eq_mul] using cost
  · let ok (w : Ω) := Protocol.distinct ((F w).algorithm.withCompute (g w)).batch
        A (2*t+1) ≤ min (n*n) (45*n*d)
    have hsum : Area.mean (fun w => μ.real {w}) (fun w => if ok w then 1 else 0) =
        μ.real {w | ok w} := by
      unfold Area.mean
      calc
        _ = ∑ w ∈ univ.filter ok, μ.real {w} := by
          rw [sum_filter]
          refine sum_congr rfl (fun w _ => ?_)
          change μ.real {w} * (if ok w then 1 else 0) = if ok w then μ.real {w} else 0
          by_cases hw : ok w <;> simp only [hw, if_true, if_false, mul_one, mul_zero]
        _ = _ := by rw [sum_measureReal_singleton]; congr 1; ext; simp
    rw [← hsum]
    simpa only [ok, RectangleMean.paid_eq_distinct] using mass

#print axioms corrected_performance
end
end Paper01.SingleLog.ScanCostMeasure
