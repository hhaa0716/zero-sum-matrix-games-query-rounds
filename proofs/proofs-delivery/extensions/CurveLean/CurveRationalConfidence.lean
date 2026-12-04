import CurveRationalModel
import CurveProjectedMW

/-! The ideal joint terminal event has mass at least 11/12, and the
finite proposal pools lose at most 1/12. Keep the resulting bound of
5/6 when choosing one finite private law for every rational input. -/
namespace Paper01.CurveRationalConfidence
open MeasureTheory Adaptive PathCollision ValueQueryModel BinaryReduction.WholeWindow
open TightMW TightMWReadout Upper.IntervalSolver FrontPrivatePath CurveJointEvent
open scoped Classical
noncomputable section
variable {n : ℕ} [NeZero n]

theorem actual_success (A : Board n) {s η : ℝ} {k d : ℕ} (hs : 0<s) (hs1 : s≤1)
    (hη : η=s/8) (he : 0≤η) (hk : 0<k) (B : ℕ) (hT : 0<B*k)
    (ht : 128*Real.log (6*(2*(n:ℝ))^2)/s^2 ≤ ((B*k:ℕ):ℝ))
    (hp : 2*((B*k:ℕ):ℝ)*(1-1/(1+η)^k)^d ≤ 1/12) :
    MeasurableSet {z | certified A s η he k d B z} ∧
      5/6 ≤ (TightProbability.outerLaw (B*k) d).real {z | certified A s η he k d B z} := by
  have base : 1 ≤ (1+η)^k := one_le_pow₀ (by linarith)
  have nonneg : 0 ≤ 1-1/(1+η)^k := sub_nonneg.mpr ((div_le_one (by positivity)).mpr base)
  let δ := (1-1/(1+η)^k)^d
  have comparison := TightTape.event_bound (TightProbability.pairLaw d) A he
    (show 0 ≤ 2*δ by dsimp only [δ]; positivity) (B*k) (TightFlat.sample A η he k d)
    (good A s)
    (fun t h v => (TightProbability.sample_bound A η he hk t h v).1)
    (fun t _ h _ v => (TightProbability.sample_bound A η he hk t h v).2)
  have same (z : TightProbability.Tape (B*k) d) :
      Upper.VaryingSeed.run (TightFlat.sample A η he k d) TightFlat.appendMove (B*k) 0 [] z =
        TightOuter.outer A η he k d (tapeAt z) B := by
    rw [FrontPrivatePath.run_eq_forward, TightFlat.outer_eq A η he hk]
    rfl
  have eqset : {z : TightProbability.Tape (B*k) d | good A s
        (Upper.VaryingSeed.run (TightFlat.sample A η he k d) (fun _ h v => v::h) (B*k) 0 [] z)} =
      {z | certified A s η he k d B z} := by
    ext z
    change good A s (Upper.VaryingSeed.run (TightFlat.sample A η he k d)
      TightFlat.appendMove (B*k) 0 [] z) ↔ _
    rw [same]
    rfl
  rw [eqset] at comparison
  refine ⟨comparison.1, ?_⟩
  have hi := ideal A hs hs1 hη (B*k) hT ht
  have cmp := comparison.2
  change _ ≤ (TightProbability.outerLaw (B*k) d).real {z | certified A s η he k d B z} at cmp
  change 2*((B*k:ℕ):ℝ)*δ ≤ _ at hp
  linarith only [hi,cmp,hp]

/-- The pathwise bill, the model's full performance record and the stronger
probability statement all concern the same public rule and decoder. -/
def Available (n : ℕ) [NeZero n] (s : ℝ) (R Q : ℕ) : Prop :=
  ∃ (Ω : Type) (m : MeasurableSpace Ω), letI := m
    ∃ μ : Measure Ω, IsProbabilityMeasure μ ∧
      ∃ (ask : Ω → Rule (Cell n) ℚ) (out : Ω → Transcript (Cell n) ℚ → Output .both n),
        ∀ A : MatrixInput n, Allowed .rational A →
          (∀ z, queryCount (observe ask R A z) ≤ Q) ∧
          Upper.SparseMatching.Performance μ ask R A Q {z | Good A s .both (out z (observe ask R A z))} ∧
          (5/6:ℝ) ≤ μ.real {z | Good A s .both (out z (observe ask R A z))}

theorem available {s : ℝ} {R Q : ℕ} (h : Available n s R Q) :
    CurveRational.Available n s R Q := by
  obtain ⟨Ω,m,μ,prob,ask,out,h⟩ := h
  exact ⟨Ω,m,μ,prob,ask,out,fun A hA => ⟨(h A hA).1,(h A hA).2.1⟩⟩

theorem of_virtual {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {N : ℕ} (s : ℝ) (R Q : ℕ)
    (ask : Ω → Rule (Cell n) ℚ) (out : Ω → Transcript (Cell n) ℚ → Output .both n)
    (board : MatrixInput n → TightMW.Board N) (win : TightMW.Board N → Ω → Prop)
    (hm : ∀ b, MeasurableSet {z | win b z})
    (hp : ∀ b, (5/6:ℝ) ≤ μ.real {z | win b z})
    (paid : ∀ A : MatrixInput n, Allowed .rational A → ∀ z, queryCount (observe ask R A z) ≤ Q)
    (correct : ∀ A : MatrixInput n, Allowed .rational A → ∀ z, win (board A) z →
      Good A s .both (out z (observe ask R A z))) : Available n s R Q := by
  let : Fact (∀ b, MeasurableSet {z | win b z}) := ⟨hm⟩
  let ν := TightCompression.law μ win
  let rep := TightCompression.representative win
  let ask' (w : TightCompression.Seed win) := ask (rep w)
  let out' (w : TightCompression.Seed win) := out (rep w)
  refine ⟨TightCompression.Seed win, inferInstance, ν, inferInstance, ask', out', ?_⟩
  intro A hA
  have cost (w : TightCompression.Seed win) : queryCount (observe ask' R A w) ≤ Q :=
    paid A hA (rep w)
  have prob : (5/6:ℝ) ≤ ν.real {w | Good A s .both (out' w (observe ask' R A w))} := calc
    (5/6:ℝ) ≤ μ.real {z | win (board A) z} := hp _
    _ = ν.real {w | win (board A) (rep w)} := (TightCompression.preserve μ win hm _).symm
    _ ≤ _ := measureReal_mono (fun w hw => correct A hA (rep w) hw)
  exact ⟨cost, BinaryReduction.CrossOriginalModel.performance_of_pathwise ν ask' R A Q _ cost
    (le_trans (by norm_num : (2/3:ℝ) ≤ 5/6) prob),prob⟩

variable {N : ℕ} [NeZero N]

theorem finite (π : Fin N → Fin n) (encode : Fin N → Fin N → ℚ → ℚ)
    (decode : (ℝ × (TightPool.Dist N × TightPool.Dist N)) → Output .both n) (s τ : ℝ) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (B k d : ℕ) (hB : 0 < B) (hk : 0 < k) (hd : 0 < d)
    (ht : 128*Real.log (6*(2*(N:ℝ))^2)/τ^2 ≤ ((B*k:ℕ):ℝ))
    (hp : 2*((B*k:ℕ):ℝ)*(1-1/(1+τ/8)^k)^d ≤ 1/12)
    (transfer : ∀ A : MatrixInput n, Allowed .rational A → ∀ p : (ℝ × (TightPool.Dist N × TightPool.Dist N)),
      let M := TightMWReadout.board (CurveProjectedMW.bits π encode (fun p => A p.1 p.2))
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
    actual_success b hτ hτ1 rfl he hk B (Nat.mul_pos hB hk) ht hp
  apply of_virtual μ s _ _ ask out (fun A => CurveProjectedMW.bits π encode (fun p => A p.1 p.2)) win
    (fun b => (cert b).1) (fun b => (cert b).2)
  · intro A _ z
    exact (CurveProjectedMW.actual π encode (fun p => A p.1 p.2) (τ/8) he k d hd
      (FrontPrivatePath.tapeAt z) B).2.1
  · intro A hA z hz
    have joint := CurveProjectedMW.certified_report π encode (fun p => A p.1 p.2)
      τ (τ/8) he k d B hd z hz
    exact transfer A hA _ joint.1 joint.2

#print axioms actual_success
#print axioms available
#print axioms of_virtual
#print axioms finite
end
end Paper01.CurveRationalConfidence
