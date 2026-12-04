import GapTightPilotDefs

/-! A finite, input-independent pilot for localization of a binary game value.
The ideal process succeeds with probability 11/12 and the finite
candidate simulation loses at most 1/12. -/
namespace Paper01.GapTightPilot
open MeasureTheory Adaptive ValueQueryModel PathCollision BinaryReduction.WholeWindow
open TightActualBinary TightMW TightPool TightBlock FrontPrivatePath
open scoped Classical
noncomputable section

private theorem pilot_success {n k d : ℕ} [NeZero n] (A : TightMW.Board n)
    {s η : ℝ} (hs : 0<s) (hs1 : s≤1) (hη : η=s/8) (he : 0≤η) (hk : 0<k)
    (B : ℕ) (hT : 0<B*k)
    (ht : 128*Real.log (6*(2*(n:ℝ))^2)/s^2 ≤ ((B*k:ℕ):ℝ))
    (hp : 2*((B*k:ℕ):ℝ)*(1-1/(1+η)^k)^d ≤ 1/12) :
    (5/6 : ℝ) ≤ (TightProbability.outerLaw (B*k) d).real
      {z | TightProbability.certified A s η he k d B z} := by
  have base : 1 ≤ (1+η)^k := one_le_pow₀ (by linarith)
  have nonneg : 0 ≤ 1-1/(1+η)^k := sub_nonneg.mpr ((div_le_one (by positivity)).mpr base)
  let δ := (1-1/(1+η)^k)^d
  have comparison := (TightTape.event_bound (TightProbability.pairLaw d) A he
    (show 0 ≤ 2*δ by dsimp only [δ]; positivity) (B*k) (TightFlat.sample A η he k d)
    (TightMWIdeal.Good A s)
    (fun t h v => (TightProbability.sample_bound A η he hk t h v).1)
    (fun t _ h _ v => (TightProbability.sample_bound A η he hk t h v).2)).2
  have same (z : TightProbability.Tape (B*k) d) :
      Upper.VaryingSeed.run (TightFlat.sample A η he k d) TightFlat.appendMove (B*k) 0 [] z =
        TightOuter.outer A η he k d (tapeAt z) B := by
    rw [run_eq_forward, TightFlat.outer_eq A η he hk]
    rfl
  have eqset : {z : TightProbability.Tape (B*k) d | TightMWIdeal.Good A s
        (Upper.VaryingSeed.run (TightFlat.sample A η he k d)
          (fun _ h v => v::h) (B*k) 0 [] z)} =
      {z | TightProbability.certified A s η he k d B z} := by
    ext z
    change TightMWIdeal.Good A s (Upper.VaryingSeed.run
      (TightFlat.sample A η he k d) TightFlat.appendMove (B*k) 0 [] z) ↔ _
    rw [same]
    rfl
  rw [eqset] at comparison
  change _ ≤ (TightProbability.outerLaw (B*k) d).real
    {z | TightProbability.certified A s η he k d B z} at comparison
  change 2*((B*k:ℕ):ℝ)*δ ≤ _ at hp
  linarith only [TightMWIdeal.success A hs hs1 hη (B*k) hT ht, comparison, hp]

private theorem compress {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} [NeZero n] (s : ℝ) (R Q : ℕ)
    (ask : Ω → Rule (Cell n) ℚ) (out : Ω → Transcript (Cell n) ℚ → ℝ)
    (win : TightMW.Board n → Ω → Prop)
    (hm : ∀ b, MeasurableSet {z | win b z})
    (hp : ∀ b, (5/6:ℝ) ≤ μ.real {z | win b z})
    (paid : ∀ A : MatrixInput n, Allowed .binary A → ∀ z, queryCount (observe ask R A z) ≤ Q)
    (correct : ∀ A : MatrixInput n, Allowed .binary A → ∀ z, win (bits A) z →
      Good A s .value (out z (observe ask R A z))) : Nonempty (Pilot n s R Q) := by
  let : Fact (∀ b, MeasurableSet {z | win b z}) := ⟨hm⟩
  let ν := TightCompression.law μ win
  let rep := TightCompression.representative win
  refine ⟨{ Ω := TightCompression.Seed win, μ := ν, ask := fun a => ask (rep a),
            out := fun a => out (rep a), cap := ?_, success := ?_ }⟩
  · exact fun A hA a => paid A hA (rep a)
  · intro A hA
    calc
      (5/6:ℝ) ≤ μ.real {z | win (bits A) z} := hp (bits A)
      _ = ν.real {a | win (bits A) (rep a)} :=
        (TightCompression.preserve μ win hm (bits A)).symm
      _ ≤ _ := measureReal_mono (fun a ha => correct A hA (rep a) ha)

private theorem simulate (n : ℕ) [NeZero n] (s η : ℝ) (hs : 0<s) (hs1 : s≤1)
    (hη : η=s/8) (B k d : ℕ) (hB : 0<B) (hk : 0<k) (hd : 0<d)
    (ht : 128*Real.log (6*(2*(n:ℝ))^2)/s^2 ≤ ((B*k:ℕ):ℝ))
    (hp : 2*((B*k:ℕ):ℝ)*(1-1/(1+η)^k)^d ≤ 1/12) :
    Nonempty (Pilot n s (2*B) (B*((k*d)^2+2*n*k))) := by
  have he : 0 ≤ η := by rw [hη]; positivity
  have hT := Nat.mul_pos hB hk
  let Tape := TightProbability.Tape (B*k) d
  let μ := TightProbability.outerLaw (B*k) d
  let win (b : TightMW.Board n) (u : Tape) := TightProbability.certified b s η he k d B u
  let K (u : Tape) := TightImplemented.kernel n η he k d (FrontPrivatePath.tapeAt u)
  let ask (u : Tape) := TightCross.rule (K u)
  let out (u : Tape) (tr : Transcript (Cell n) ℚ) :=
    (TightImplemented.report (TightCross.readout (K u) B tr)).1
  apply compress μ s (2*B) (B*((k*d)^2+2*n*k)) ask out win
    (fun b => (TightProbability.actual_success b hs hs1 hη he hk B hT ht hp).1)
    (fun b => pilot_success b hs hs1 hη he hk B hT ht hp)
  · intro A _ u
    have ha := TightImplemented.actual (fun p => A p.1 p.2) η he k d hd
      (FrontPrivatePath.tapeAt u) B
    simpa only [sq, observe, ask, K] using ha.2.1.trans (min_le_right _ _)
  · intro A hA u hu
    let tr := observe ask (2*B) A u
    let h := TightOuter.outer (bits A) η he k d (FrontPrivatePath.tapeAt u) B
    have board_eq : TightBlock.bitBoard (fun p => A p.1 p.2) = bits A := by
      funext i j
      by_cases hij : A i j = 1 <;> simp [TightBlock.bitBoard, bits, hij]
    have hread : TightCross.readout (K u) B tr = TightState.fromHist (bits A) h := by
      simpa only [tr, observe, ask, K, h, board_eq] using
        (TightImplemented.actual (fun p => A p.1 p.2) η he k d hd (FrontPrivatePath.tapeAt u) B).2.2
    change |(TightImplemented.report (TightCross.readout (K u) B tr)).1 -
      Upper.IntervalSolver.gameValue (fun i j => (A i j : ℝ))| ≤ s/2
    rw [hread, ← real_bits A hA]
    exact hu

private theorem full_table (n : ℕ) [NeZero n] (s : ℝ) (hs : 0 ≤ s) :
    Nonempty (Pilot n s 1 (n^2)) := by
  obtain ⟨ask,out,h⟩ := TightFullTable.exact_value n .binary s hs
  refine ⟨{ Ω := Unit, μ := Measure.dirac (), ask := ask, out := out,
            cap := fun A ha => (h A ha).1, success := ?_ }⟩
  intro A ha
  let W := {z | Good A s .value (out z (observe ask 1 A z))}
  have good : (2/3:ℝ) ≤ (Measure.dirac ()).real W := (h A ha).2.win
  by_cases hx : () ∈ W
  · have hW : W = Set.univ := Set.eq_univ_of_forall (fun z => by cases z; exact hx)
    change (5/6:ℝ) ≤ (Measure.dirac ()).real W
    rw [hW,probReal_univ]
    norm_num
  · have hW : W = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun z => by cases z; exact hx)
    rw [hW, measureReal_empty] at good
    norm_num at good

theorem uniform :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ u : ℝ, 0 < u → u ≤ 1 →
      ∃ R Q : ℕ, (∀ [NeZero n], Nonempty (Pilot n u R Q)) ∧
        (R:ℝ) ≤ 2050/u ∧ (Q:ℝ) ≤ min ((n:ℝ)^2) (6150*n*Real.log n/u^2) := by
  apply TightValueBounds.assemble (fun n u R Q => ∀ [NeZero n], Nonempty (Pilot n u R Q))
  · exact fun n _ s hs _ => full_table n s hs
  · intro n hn hx s hs hs1 _
    obtain ⟨hk,hB,_,_,horizon⟩ := TightGeneralParams.finite hn hx hs hs1
    obtain ⟨hd,tail⟩ := TightGeometric.tail_actual hn hx hs hs1
    exact simulate n s (s/8) hs hs1 rfl
      (TightGeneralParams.blocks s) (TightGeneralParams.width n s)
      (TightGeneralParams.draws n s) hB hk hd horizon tail

#print axioms uniform
end
end Paper01.GapTightPilot
