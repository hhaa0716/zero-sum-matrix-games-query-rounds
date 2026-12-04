import SingleLog.CumulativeOutput
import SingleLog.ExactBranch
import SingleLog.ScanCostMeasure

/-! The last rectangle suffices to decode the full cumulative trajectory.
On each affordable path the original transcript rule returns its joint
estimate and strategies. The rule and decoder do not take a board or a
regret bound as an argument. -/
namespace Paper01.SingleLog.ScanDecoder

open RectangleRun CumulativeScan CumulativeBounds CumulativeOutput
open Paper01.Adaptive Paper01.Upper.CausalCompiler Paper01.Upper.IntervalSolver
open BinaryReduction.CrossOracleCompiler BinaryReduction.CrossExplicitCompiler

noncomputable section
variable {n T K m : ℕ} {W Y : Type}

/-- These are statements on the actual corrected scanner, including its
paired selections on the last rectangle. -/
structure PathBounds (L : Local n T K m W Y) (A : Table n) (R : ℝ) : Prop where
  row : AwakeBound (T:=T) (fun a => L.algorithm.rows (L.algorithm.stage A a)) (rowDelta L A) R
  col : AwakeBound (T:=T) (fun a => L.algorithm.cols (L.algorithm.stage A a)) (colDelta L A) R
  inside : ∀ (a : Fin T) z, ((L.selections A a).row z,(L.selections A a).col z) ∈
    L.algorithm.rectangle (L.algorithm.stage A a)

/-- Project the two empirical strategies and the observed midpoint into
the same report type as the full-table branch. -/
def readTrace (tr : TraceData n T K) (hT : 1<T) (hK : 0<K) : ExactBranch.Report n :=
  let b := report tr hT hK 0
  (midpoint b, b.row, b.col)

def result (L : Local n T K m W Y) (hT : 1<T) (hK : 0<K) (A : Table n) :
    ExactBranch.Report n := readTrace (observe L A) hT hK

theorem causal (L : Local n T K m W Y) (hT : 1<T) (hK : 0<K) :
    Causal (fun _ => True) (plan L.algorithm.batch) (result L hT hK) (2*T-1) := by
  have observed := observe_causal L (by omega)
  exact ⟨observed.next,fun A B ha hb hagree =>
    congrArg (fun tr => readTrace tr hT hK) (observed.final A B ha hb hagree)⟩

theorem result_joint [NeZero n] (L : Local n T K m W Y) (A : Table n)
    (hT : 1<T) (hK : 0<K) (hA : ∀ c, 0≤A c ∧ A c≤1) {R s : ℝ} (hR : 0≤R)
    (path : PathBounds L A R) (target : 1+4*R ≤ s*((T:ℝ)-1)) :
    ExactBranch.jointGood A s (result L hT hK A) := by
  obtain ⟨gap,value⟩ := joint_output L A hT hK hA hR path.row path.col path.inside target
  refine ⟨?_,gap⟩
  change |midpoint (report (observe L A) hT hK 0) - gameValue (payoff A)| ≤ s/2
  rw [midpoint_report (observe L A) hT hK 0 R]
  exact value

def ask (L : Local n T K m W Y) (Q : ℕ) : Rule (Cell n) ℚ :=
  rule 0 L.algorithm.batch Q

def decode (L : Local n T K m W Y) (hT : 1<T) (hK : 0<K) :
    Transcript (Cell n) ℚ → ExactBranch.Report n :=
  read 0 (result L hT hK)

/-- Uniform hard cap on every path, including failed or truncated paths.
The success premise counts distinct entries in the same scanner that supplies
the two strategies. -/
theorem actual_joint_path [NeZero n] (L : Local n T K m W Y) (A : Table n)
    (hT : 1<T) (hK : 0<K) (Q : ℕ) (hA : ∀ c, 0≤A c ∧ A c≤1) {R s : ℝ} (hR : 0≤R)
    (path : PathBounds L A R) (target : 1+4*R ≤ s*((T:ℝ)-1)) :
    let tr := run (ask L Q) (fun _ => A) (2*T-1)
    tr.length = 2*T-1 ∧ queryCount tr ≤ Q ∧
      (Protocol.distinct L.algorithm.batch A (2*T-1) ≤ Q →
        ExactBranch.jointGood A s (decode L hT hK tr)) := by
  obtain ⟨len,cost,faithful⟩ := explicit_run (causal L hT hK) 0 Q A
  refine ⟨len,cost,fun affordable => ?_⟩
  change ExactBranch.jointGood A s (read 0 (result L hT hK) _)
  rw [ask, faithful affordable]
  exact result_joint L A hT hK hA hR path target

/-- Use the corrected selector in both the scan and the output analysis. -/
def corrected (L : Local n T K m W Y) (g : CumulativeScan.State n T W → Table n → Moves n K W) :
    Local n T K m W Y := { L with select := g }

theorem corrected_algorithm (L : Local n T K m W Y)
    (g : CumulativeScan.State n T W → Table n → Moves n K W) :
    (corrected L g).algorithm = L.algorithm.withCompute g := rfl

open MeasureTheory

/-- Only tapes in the joint event need a regret bound for the raw
scheme; the budget still holds on every tape. -/
theorem performance_on {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [NeZero n]
    (L : Ω → Local n T K m W Y) (hT : 1<T) (hK : 0<K) (Q : ℕ) (s : ℝ)
    (A : Table n) (hA : ∀ c, 0≤A c ∧ A c≤1) (good : Ω → Prop)
    (path : ∀ w, good w → ∃ R, 0≤R ∧ PathBounds (L w) A R ∧ 1+4*R ≤ s*((T:ℝ)-1))
    (within : (2:ℝ)/3 ≤ μ.real {w | good w ∧ Protocol.distinct (L w).algorithm.batch A (2*T-1) ≤ Q}) :
    (∀ w, let tr := run (ask (L w) Q) (fun _ => A) (2*T-1)
          tr.length = 2*T-1 ∧ queryCount tr ≤ Q) ∧
    (2:ℝ)/3 ≤ μ.real {w | ExactBranch.jointGood A s
      (decode (L w) hT hK (run (ask (L w) Q) (fun _ => A) (2*T-1)))} := by
  constructor
  · exact fun _ => ⟨run_length ..,capped_budget ..⟩
  · refine within.trans (measureReal_mono ?_)
    intro w ⟨ok,hw⟩
    obtain ⟨R,hR,hpath,htarget⟩ := path w ok
    exact (actual_joint_path (L w) A hT hK Q hA hR hpath htarget).2.2 hw

/-- The same fixed rules and decoders work for every input. Affordability
on the input is one event for estimating the value and returning both
strategies. The regret bound may depend on the input and the tape. -/
theorem performance_of_affordable {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [NeZero n]
    (L : Ω → Local n T K m W Y) (hT : 1<T) (hK : 0<K) (Q : ℕ) (s : ℝ)
    (A : Table n) (hA : ∀ c, 0≤A c ∧ A c≤1)
    (path : ∀ w, ∃ R, 0≤R ∧ PathBounds (L w) A R ∧ 1+4*R ≤ s*((T:ℝ)-1))
    (affordable : (2:ℝ)/3 ≤ μ.real {w | Protocol.distinct (L w).algorithm.batch A (2*T-1) ≤ Q}) :
    (∀ w, let tr := run (ask (L w) Q) (fun _ => A) (2*T-1)
          tr.length = 2*T-1 ∧ queryCount tr ≤ Q) ∧
    (2:ℝ)/3 ≤ μ.real {w | ExactBranch.jointGood A s
      (decode (L w) hT hK (run (ask (L w) Q) (fun _ => A) (2*T-1)))} := by
  apply performance_on μ L hT hK Q s A hA (fun _ => True) (fun w _ => path w)
  simpa only [true_and] using affordable

/-- The trajectory decoder and the cost analysis refer to one corrected
query plan. Its two moments are measured on the raw scan; all accuracy
hypotheses concern the corrected scan, including any later divergence. -/
theorem corrected_performance {Ω : Type} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] [NeZero n]
    (d : ℕ) (F : Ω → Local n T K (RectangleMean.seedSize n d) W Y)
    (g : Ω → CumulativeScan.State n T W → Table n → Moves n K W)
    (test : Ω → CumulativeScan.State n T W → Table n → Prop)
    (hT : 1<T) (hK : 0<K) (hd : 0<d) (hKt : K*(T-1)≤d) (s : ℝ)
    (A : Table n) (hA : ∀ c, 0≤A c ∧ A c≤1)
    (path : ∀ w, ∃ R, 0≤R ∧ PathBounds (corrected (F w) (g w)) A R ∧ 1+4*R ≤ s*((T:ℝ)-1))
    (same : ∀ w state M, ¬test w state M → g w state M = (F w).select state M)
    (rMoment : Area.mean (fun w => μ.real {w})
      (fun w => (((F w).algorithm.stage A (T-1)).rowViol.card:ℝ)^2) ≤ 2*n*d)
    (cMoment : Area.mean (fun w => μ.real {w})
      (fun w => (((F w).algorithm.stage A (T-1)).colViol.card:ℝ)^2) ≤ 2*n*d)
    [∀ w, Decidable ((F w).algorithm.triggered (test w) A (T-1))]
    (rare : Area.mean (fun w => μ.real {w})
      (fun w => if (F w).algorithm.triggered (test w) A (T-1) then 1 else 0) ≤
        1/(8*(2*(n:ℝ))^3)) :
    let G := fun w => corrected (F w) (g w)
    let Q := min (n*n) (45*n*d)
    (∀ w, let tr := run (ask (G w) Q) (fun _ => A) (2*T-1)
          tr.length = 2*T-1 ∧ queryCount tr ≤ Q) ∧
    (2:ℝ)/3 ≤ μ.real {w | ExactBranch.jointGood A s
      (decode (G w) hT hK (run (ask (G w) Q) (fun _ => A) (2*T-1)))} := by
  have cost := ScanCostMeasure.corrected_performance μ (T-1) d F g test A
    (Nat.pos_of_ne_zero (NeZero.ne n)) hd hKt same rMoment cMoment rare
  have horizon : 2*(T-1)+1 = 2*T-1 := by omega
  apply performance_of_affordable μ _ hT hK _ s A hA path
  simpa only [corrected_algorithm, ← horizon] using cost.2

#print axioms actual_joint_path
#print axioms performance_of_affordable
#print axioms corrected_performance
end
end Paper01.SingleLog.ScanDecoder
