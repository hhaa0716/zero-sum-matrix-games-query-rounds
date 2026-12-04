import CurveConfidenceUniform

/-! A finite first-stage tape for localization on all bounded rational
games. The public scalar rule has the stronger 5/6 per-input success rate. -/
namespace Paper01.CurveRationalFinitePilot
open MeasureTheory Adaptive PathCollision ValueQueryModel BinaryReduction.WholeWindow
open Filter
noncomputable section

structure Pilot (n : ℕ) [NeZero n] (s : ℝ) (R Q : ℕ) where
  Ω : Type
  [fin : Fintype Ω]
  [meas : MeasurableSpace Ω]
  [discrete : MeasurableSingletonClass Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  ask : Ω → Rule (Cell n) ℚ
  out : Ω → Transcript (Cell n) ℚ → ℝ
  cap : ∀ A : MatrixInput n, Allowed .rational A → ∀ z, queryCount (observe ask R A z) ≤ Q
  success : ∀ A : MatrixInput n, Allowed .rational A →
    (5/6:ℝ) ≤ μ.real {z | Good A s .value (out z (observe ask R A z))}

attribute [instance] Pilot.fin Pilot.meas Pilot.discrete Pilot.prob

abbrev Available (n : ℕ) [NeZero n] (s : ℝ) (R Q : ℕ) := Nonempty (Pilot n s R Q)

private theorem projected {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n N : ℕ} [NeZero n] (s : ℝ) (R Q : ℕ)
    (ask : Ω → Rule (Cell n) ℚ) (out : Ω → Transcript (Cell n) ℚ → Output .both n)
    (board : MatrixInput n → TightMW.Board N) (win : TightMW.Board N → Ω → Prop)
    (hm : ∀ b, MeasurableSet {z | win b z}) (hp : ∀ b, (5/6:ℝ) ≤ μ.real {z | win b z})
    (paid : ∀ A : MatrixInput n, Allowed .rational A → ∀ z, queryCount (observe ask R A z) ≤ Q)
    (correct : ∀ A : MatrixInput n, Allowed .rational A → ∀ z, win (board A) z →
      Good A s .both (out z (observe ask R A z))) : Available n s R Q := by
  let : Fact (∀ b, MeasurableSet {z | win b z}) := ⟨hm⟩
  let ν := TightCompression.law μ win
  let rep := TightCompression.representative win
  let : Fintype (TightCompression.Seed win) := Fintype.ofFinite _
  let ask' (a : TightCompression.Seed win) := ask (rep a)
  let out' (a : TightCompression.Seed win) (tr : Transcript (Cell n) ℚ) := (out (rep a) tr).1
  refine ⟨{ Ω := TightCompression.Seed win, μ := ν, ask := ask', out := out',
             cap := fun A hA w => paid A hA (rep w), success := ?_ }⟩
  intro A hA
  calc
    (5/6:ℝ) ≤ μ.real {z | win (board A) z} := hp _
    _ = ν.real {w | win (board A) (rep w)} := (TightCompression.preserve μ win hm _).symm
    _ ≤ _ := measureReal_mono (fun w hw => (correct A hA (rep w) hw).1)

private theorem finite {n N : ℕ} [NeZero n] [NeZero N]
    (π : Fin N → Fin n) (encode : Fin N → Fin N → ℚ → ℚ)
    (decode : (ℝ × (TightPool.Dist N × TightPool.Dist N)) → Output .both n)
    (s τ : ℝ) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (B k d : ℕ) (hB : 0 < B) (hk : 0 < k) (hd : 0 < d)
    (ht : 128*Real.log (6*(2*(N:ℝ))^2)/τ^2 ≤ ((B*k:ℕ):ℝ))
    (hp : 2*((B*k:ℕ):ℝ)*(1-1/(1+τ/8)^k)^d ≤ 1/12)
    (transfer : ∀ A : MatrixInput n, Allowed .rational A →
      ∀ p : (ℝ × (TightPool.Dist N × TightPool.Dist N)),
      let M := TightMWReadout.board (CurveProjectedMW.bits π encode (fun ij => A ij.1 ij.2))
      |p.1 - Upper.IntervalSolver.gameValue M| ≤ τ/2 →
      Upper.IntervalSolver.fullGap M p.2.1 p.2.2 ≤ τ → Good A s .both (decode p)) :
    Available n s (2*B) (min (n^2) (B*((k*d)^2+2*n*k))) := by
  have he : 0 ≤ τ/8 := by positivity
  let μ := TightProbability.outerLaw (B*k) d
  let K (z : TightProbability.Tape (B*k) d) :=
    CurveProjectedMW.kernel π encode (τ/8) he k d (FrontPrivatePath.tapeAt z)
  let ask (z : TightProbability.Tape (B*k) d) := TightCross.rule (K z)
  let out (z : TightProbability.Tape (B*k) d) (tr : Transcript (Cell n) ℚ) :=
    decode (TightImplemented.report (TightCross.readout (K z) B tr))
  let win (b : TightMW.Board N) (z : TightProbability.Tape (B*k) d) :=
    CurveJointEvent.certified b τ (τ/8) he k d B z
  have cert (b : TightMW.Board N) :
      MeasurableSet {z | win b z} ∧ (5/6:ℝ) ≤ μ.real {z | win b z} :=
    CurveRationalConfidence.actual_success b hτ hτ1 rfl he hk B (Nat.mul_pos hB hk) ht hp
  apply projected μ s _ _ ask out (fun A => CurveProjectedMW.bits π encode (fun ij => A ij.1 ij.2)) win
    (fun b => (cert b).1) (fun b => (cert b).2)
  · intro A _ z
    exact (CurveProjectedMW.actual π encode (fun ij => A ij.1 ij.2) (τ/8) he k d hd
      (FrontPrivatePath.tapeAt z) B).2.1
  · intro A hA z hz
    have joint := CurveProjectedMW.certified_report π encode (fun ij => A ij.1 ij.2)
      τ (τ/8) he k d B hd z hz
    exact transfer A hA _ joint.1 joint.2

theorem uniform :
    ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, 1/Real.log n ≤ τ → τ ≤ 1 →
      ∃ R Q : ℕ, (∀ [NeZero n], Available n τ R Q) ∧
        (R:ℝ) ≤ 4100/τ ∧ (Q:ℝ) ≤ min ((n:ℝ)^2) (24600*n*Real.log n/τ^2) := by
  filter_upwards [CurvePhysicalUniform.resources] with n hn
  obtain ⟨hx,params⟩ := hn
  intro τ hτ hτ1
  obtain ⟨hpos,hle,B,k,l,hB,hk,hl,ht,hp,hr,hq⟩ := params τ hτ hτ1
  let d := CurveLiftTolerance.phases n
  have hd : 1 ≤ d := (CurveLiftTolerance.budget hx).1
  obtain ⟨hv,hg⟩ := CurveRationalConfidence.uniform_tolerance hx hτ
  let bill := B*((k*l)^2+2*n*k)
  refine ⟨2*B,min (n^2) bill,?_,hr,le_min ?_ ?_⟩
  · intro nz
    let : NeZero d := ⟨by omega⟩
    let : NeZero (n*d) := ⟨(Nat.mul_pos (NeZero.pos n) (NeZero.pos d)).ne'⟩
    apply finite (CurvePhasePayoff.label n d) (CurvePhasePayoff.encode n d)
      (CurvePhasePayoff.decode n d) τ (τ/2) hpos hle B k l hB hk hl ht hp
    intro A hA p _ hval hgap
    have rounded := CurvePhasePayoff.report_transfer d A hA p (τ/2) hval hgap
    exact CurveRoundTransfer.good (d:=d) (NeZero.pos d) A hA (τ/2) τ _ rounded hv hg
  · exact_mod_cast min_le_left (n^2) bill
  · exact (Nat.cast_le.mpr (min_le_right (n^2) bill)).trans hq

#print axioms uniform
end
end Paper01.CurveRationalFinitePilot
