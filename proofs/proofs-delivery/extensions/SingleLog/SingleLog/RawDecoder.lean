import SingleLog.ScanDecoder
import SingleLog.RawAffordable

/-! The uncorrected scanner already suffices for the bounded-error
protocol. Only the intersection of affordable paths and paths without
a wealth overflow needs the deterministic accuracy certificate. -/
namespace Paper01.SingleLog.RawDecoder

open RectangleRun CumulativeScan ScanDecoder MeasureTheory Paper01.Adaptive
noncomputable section
variable {n T K : ℕ} {W Y Ω : Type} [Fintype Ω] [MeasurableSpace Ω]
  [MeasurableSingletonClass Ω]

/-- Same private tape, same uncorrected choices, same run for the charged
batches, the estimate, and the full-gap strategies. -/
theorem raw_performance (μ : Measure Ω) [IsProbabilityMeasure μ] [NeZero n]
    (d : ℕ) (F : Ω → Local n T K (RectangleMean.seedSize n d) W Y)
    (test : Ω → State n T W → Table n → Prop)
    (hT : 1<T) (hK : 0<K) (hd : 0<d) (hKt : K*(T-1)≤d) (s : ℝ)
    (A : Table n) (hA : ∀ c, 0≤A c ∧ A c≤1)
    (path : ∀ w, ¬(F w).algorithm.triggered (test w) A (T-1) →
      ∃ R, 0≤R ∧ PathBounds (F w) A R ∧ 1+4*R ≤ s*((T:ℝ)-1))
    (rMoment : Area.mean (fun w => μ.real {w})
      (fun w => (((F w).algorithm.stage A (T-1)).rowViol.card:ℝ)^2) ≤ 2*n*d)
    (cMoment : Area.mean (fun w => μ.real {w})
      (fun w => (((F w).algorithm.stage A (T-1)).colViol.card:ℝ)^2) ≤ 2*n*d)
    (rare : μ.real {w | (F w).algorithm.triggered (test w) A (T-1)} ≤ 1/64) :
    let Q := min (n*n) (45*n*d)
    (∀ w, let tr := run (ask (F w) Q) (fun _ => A) (2*T-1)
          tr.length = 2*T-1 ∧ queryCount tr ≤ Q) ∧
    (2:ℝ)/3 ≤ μ.real {w | ExactBranch.jointGood A s
      (decode (F w) hT hK (run (ask (F w) Q) (fun _ => A) (2*T-1)))} := by
  have good := (RawAffordable.raw_performance μ (T-1) d F test A
    (Nat.pos_of_ne_zero (NeZero.ne n)) hd hKt rMoment cMoment rare).2
  apply performance_on μ F hT hK _ s A hA _ path
  simpa only [show 2*(T-1)+1 = 2*T-1 by omega] using good

#print axioms raw_performance
end
end Paper01.SingleLog.RawDecoder
