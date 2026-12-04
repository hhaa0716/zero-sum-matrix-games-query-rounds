import SingleLog.RawMean
import SingleLog.MeasureProtocol

/-! The uncorrected scanner pays the last accumulated rectangle and at
most two whole-support scans per previous stage. Its expected cost leaves
room to discard both over-budget paths and paths on which wealth overflowed. -/
namespace Paper01.SingleLog.RawAffordable

open Finset RectangleRun CumulativeScan MeasureTheory
noncomputable section
variable {n T K : ℕ} {W Y Ω : Type} [Fintype Ω] [MeasurableSpace Ω]
  [MeasurableSingletonClass Ω]

/-- This expectation counts distinct physical cells of the actual raw
scan, with the row and column violation moments taken on that same scan. -/
theorem raw_mean (μ : Measure Ω) [IsProbabilityMeasure μ] (t d : ℕ)
    (F : Ω → Local n T K (RectangleMean.seedSize n d) W Y) (A : Table n)
    (hn : 0<n) (hd : 0<d) (hKt : K*t≤d)
    (rMoment : Area.mean (fun w => μ.real {w})
      (fun w => (((F w).algorithm.stage A t).rowViol.card:ℝ)^2) ≤ 2*n*d)
    (cMoment : Area.mean (fun w => μ.real {w})
      (fun w => (((F w).algorithm.stage A t).colViol.card:ℝ)^2) ≤ 2*n*d) :
    (∫ w, (Protocol.distinct (F w).algorithm.batch A (2*t+1) : ℝ) ∂μ) ≤ 14*n*d := by
  have total : ∑ w : Ω, μ.real {w} = 1 := by
    rw [sum_measureReal_singleton]; simp
  have h := RawMean.expected_raw (fun w => μ.real {w}) t d F A hn hd hKt
    (fun _ => measureReal_nonneg) total rMoment cMoment
  rw [integral_fintype Integrable.of_finite]
  simpa only [Area.mean, RectangleMean.paid_eq_distinct, smul_eq_mul] using h

private theorem event_mass (μ : Measure Ω) [IsProbabilityMeasure μ] (p : Ω → Prop) [DecidablePred p] :
    Area.mean (fun w => μ.real {w}) (fun w => if p w then 1 else 0) = μ.real {w | p w} := by
  classical
  unfold Area.mean
  calc
    _ = ∑ w ∈ univ.filter p, μ.real {w} := by
      rw [sum_filter]
      exact sum_congr rfl (fun w _ => by by_cases hw : p w <;> simp [hw])
    _ = _ := by rw [sum_measureReal_singleton]; congr 1; ext; simp

/-- On a set of tapes of measure at least two thirds the full raw
trajectory stays below the wealth threshold and all its queries fit the
hard cap. The two favorable conditions are imposed on one run. -/
theorem raw_performance (μ : Measure Ω) [IsProbabilityMeasure μ] (t d : ℕ)
    (F : Ω → Local n T K (RectangleMean.seedSize n d) W Y)
    (test : Ω → State n T W → Table n → Prop) (A : Table n)
    (hn : 0<n) (hd : 0<d) (hKt : K*t≤d)
    (rMoment : Area.mean (fun w => μ.real {w})
      (fun w => (((F w).algorithm.stage A t).rowViol.card:ℝ)^2) ≤ 2*n*d)
    (cMoment : Area.mean (fun w => μ.real {w})
      (fun w => (((F w).algorithm.stage A t).colViol.card:ℝ)^2) ≤ 2*n*d)
    (rare : μ.real {w | (F w).algorithm.triggered (test w) A t} ≤ 1/64) :
    (∫ w, (Protocol.distinct (F w).algorithm.batch A (2*t+1) : ℝ) ∂μ) ≤ 14*n*d ∧
      (2:ℝ)/3 ≤ μ.real {w | ¬(F w).algorithm.triggered (test w) A t ∧
        Protocol.distinct (F w).algorithm.batch A (2*t+1) ≤ min (n*n) (45*n*d)} := by
  classical
  have total : ∑ w : Ω, μ.real {w} = 1 := by
    rw [sum_measureReal_singleton]; simp
  have bill := RawMean.expected_raw (fun w => μ.real {w}) t d F A hn hd hKt
    (fun _ => measureReal_nonneg) total rMoment cMoment
  refine ⟨raw_mean μ t d F A hn hd hKt rMoment cMoment,?_⟩
  let bad w := (F w).algorithm.triggered (test w) A t
  have rare' : Area.mean (fun w => μ.real {w}) (fun w => if bad w then 1 else 0) ≤ 1/64 := by
    rw [event_mass]; exact rare
  have joint := (RawMean.joint_raw (fun w => μ.real {w}) (fun w => (F w).algorithm) A t d
    bad hn hd (fun _ => measureReal_nonneg) total bill rare').2
  rw [event_mass] at joint
  simpa only [RectangleMean.paid_eq_distinct, and_comm, bad] using joint

#print axioms raw_mean
#print axioms raw_performance
end
end Paper01.SingleLog.RawAffordable
