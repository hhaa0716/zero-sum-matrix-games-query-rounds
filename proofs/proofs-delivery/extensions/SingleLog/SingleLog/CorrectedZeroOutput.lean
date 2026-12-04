import SingleLog.ScanDecoder

/-! Zero-error stopping convention for the corrected cumulative scan. The
actual uncapped rule charges each queried cell once. The displayed rule
and decoder are fixed independently of the input and its regret bound. -/
namespace Paper01.SingleLog.CorrectedZeroOutput

open RectangleRun CumulativeScan MeasureTheory
open Paper01.Adaptive Paper01.Upper.CausalCompiler Paper01.Upper.CachedCompiler
open BinaryReduction.CrossOracleCompiler
noncomputable section

variable {n T K m : ℕ} {W Y : Type}

def decode (L : Local n T K m W Y) (hT : 1<T) (hK : 0<K) :
    Transcript (Cell n) ℚ → ExactBranch.Report n :=
  readOutput (ScanDecoder.result L hT hK (fun _ => 0)) (fun _ => True)
    (cached (plan L.algorithm.batch)) (ScanDecoder.result L hT hK) (2*T-1)

/-- The untruncated transcript yields the same observable report on every
tape. Its bill counts the distinct cells requested through the last rectangle. -/
theorem actual_path [NeZero n] (L : Local n T K m W Y) (A : Table n)
    (hT : 1<T) (hK : 0<K) (hA : ∀ c, 0≤A c ∧ A c≤1) {R s : ℝ} (hR : 0≤R)
    (path : ScanDecoder.PathBounds L A R) (target : 1+4*R ≤ s*((T:ℝ)-1)) :
    let tr := run (RectangleMean.ask L.algorithm) (fun _ => A) (2*T-1)
    tr.length = 2*T-1 ∧ queryCount tr = Protocol.distinct L.algorithm.batch A (2*T-1) ∧
      ExactBranch.jointGood A s (decode L hT hK tr) := by
  let F := L.algorithm
  have horizon : 2*(T-1)+1 = 2*T-1 := by omega
  have bill := RectangleMean.paid_eq_distinct F A (T-1)
  have measured := compiled_output (cached_causal (ScanDecoder.causal L hT hK)) A trivial
    (ScanDecoder.result L hT hK (fun _ => 0))
  refine ⟨run_length .., ?_, ?_⟩
  · simpa only [RectangleMean.paid, horizon, F] using bill
  · change ExactBranch.jointGood A s (readOutput _ _ _ _ _ _)
    unfold RectangleMean.ask
    rw [measured]
    exact ScanDecoder.result_joint L A hT hK hA hR path target

/-- Joint value and strategy accuracy holds for every private tape of the
corrected scan, with its tape-averaged query count at most `15*n*d`. -/
theorem corrected_zero_error {Ω : Type} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] [NeZero n]
    (d : ℕ) (F : Ω → Local n T K (RectangleMean.seedSize n d) W Y)
    (g : Ω → State n T W → Table n → Moves n K W)
    (test : Ω → State n T W → Table n → Prop)
    (hT : 1<T) (hK : 0<K) (hd : 0<d) (hKt : K*(T-1)≤d) (s : ℝ)
    (A : Table n) (hA : ∀ c, 0≤A c ∧ A c≤1)
    (path : ∀ w, ∃ R, 0≤R ∧ ScanDecoder.PathBounds (ScanDecoder.corrected (F w) (g w)) A R ∧
      1+4*R ≤ s*((T:ℝ)-1))
    (same : ∀ w state M, ¬test w state M → g w state M = (F w).select state M)
    (rMoment : Area.mean (fun w => μ.real {w})
      (fun w => (((F w).algorithm.stage A (T-1)).rowViol.card:ℝ)^2) ≤ 2*n*d)
    (cMoment : Area.mean (fun w => μ.real {w})
      (fun w => (((F w).algorithm.stage A (T-1)).colViol.card:ℝ)^2) ≤ 2*n*d)
    [∀ w, Decidable ((F w).algorithm.triggered (test w) A (T-1))]
    (rare : Area.mean (fun w => μ.real {w})
      (fun w => if (F w).algorithm.triggered (test w) A (T-1) then 1 else 0) ≤
        1/(8*(2*(n:ℝ))^3)) :
    let G := fun w => ScanDecoder.corrected (F w) (g w)
    let tr := fun w => run (RectangleMean.ask (G w).algorithm) (fun _ => A) (2*T-1)
    (∀ w, (tr w).length = 2*T-1 ∧ ExactBranch.jointGood A s (decode (G w) hT hK (tr w))) ∧
      (∫ w, (queryCount (tr w):ℝ) ∂μ) ≤ 15*n*d := by
  let G := fun w => ScanDecoder.corrected (F w) (g w)
  let tr := fun w => run (RectangleMean.ask (G w).algorithm) (fun _ => A) (2*T-1)
  have each (w : Ω) : (tr w).length = 2*T-1 ∧
      queryCount (tr w) = Protocol.distinct (G w).algorithm.batch A (2*T-1) ∧
      ExactBranch.jointGood A s (decode (G w) hT hK (tr w)) := by
    obtain ⟨R, hR, hp, hw⟩ := path w
    exact actual_path (G w) A hT hK hA hR hp hw
  refine ⟨fun w => ⟨(each w).1,(each w).2.2⟩, ?_⟩
  change (∫ w, (queryCount (tr w) : ℝ) ∂μ) ≤ _
  simp only [fun w => (each w).2.1]
  have cost := (ScanCostMeasure.corrected_performance μ (T-1) d F g test A
    (Nat.pos_of_ne_zero (NeZero.ne n)) hd hKt same rMoment cMoment rare).1
  simpa only [G, ScanDecoder.corrected_algorithm, show 2*(T-1)+1 = 2*T-1 by omega] using cost

#print axioms actual_path
#print axioms corrected_zero_error
end
end Paper01.SingleLog.CorrectedZeroOutput
