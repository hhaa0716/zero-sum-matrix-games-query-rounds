import TightActualBinary
import TightTails
import TightValueBounds

/-! A single stage for the bounded-denominator stopping rule. The two
endpoints are computed from the paid transcript. Each interval is sound,
including on a bad random tape. With probability at least five sixths the
actual width meets the requested precision. -/
namespace Paper01.FareyTightStage
open TightMW TightMWReadout Upper.IntervalSolver MeasureTheory FrontPrivatePath
open Adaptive ValueQueryModel PathCollision BinaryReduction.WholeWindow
open scoped Classical
noncomputable section
variable {n : ℕ} [NeZero n]

def endpoints (state : TightState.S n) : ℝ × ℝ :=
  (((state.hist.length : ℝ) - Finset.univ.sup state.colCount) / state.hist.length,
    (Finset.univ.sup state.rowCount : ℕ) / (state.hist.length : ℝ))

private def narrow (A : TightMW.Board n) (s : ℝ) (h : Hist n) : Prop :=
  (endpoints (TightState.fromHist A h)).2 - (endpoints (TightState.fromHist A h)).1 ≤ s

private instance (A : TightMW.Board n) (s : ℝ) : DecidablePred (narrow A s) :=
  fun _ => Classical.propDecidable _

private theorem ideal (A : TightMW.Board n) {s η : ℝ} (hs : 0<s) (hs1 : s≤1)
    (hη : η=s/8) (T : ℕ) (hT : 0<T)
    (ht : 128*Real.log (6*(2*(n:ℝ))^2)/s^2 ≤ (T:ℝ)) :
    11/12 ≤ ev A η T [] (fun h => if narrow A s h then 1 else 0) := by
  classical
  have he : 0 ≤ η := by rw [hη]; positivity
  have term (h : Hist n) (hlen : h.length = T) (bad : ¬ narrow A s h) :
      (1+η)^((1+s)*(T:ℝ)) ≤ phi A η h := by
    have large : (1+s)*(T:ℝ) < (rowMax A h:ℝ) + (colMax A h:ℝ) := by
      by_contra! lo
      apply bad
      change (rowMax A h : ℝ)/h.length - ((h.length:ℝ)-colMax A h)/h.length ≤ s
      rw [hlen, ← sub_div, div_le_iff₀ (Nat.cast_pos.mpr hT)]
      linarith
    have expo := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 1+η by linarith)
      (show (1+s)*(T:ℝ) ≤ ((rowMax A h+colMax A h:ℕ):ℝ) by exact_mod_cast large.le)
    rw [Real.rpow_natCast] at expo
    exact expo.trans (potential_lower A h η he)
  have mean := ev_phi_le A he T []
  rw [phi_empty, mul_comm] at mean
  have prob := TightMWMarkov.bad_mass A hs hs1 hη T ht (fun h => ¬ narrow A s h) term mean
  have total := TightMWMarkov.ev_add_eq_one_of_length A he
    (fun h => if narrow A s h then (1:ℝ) else 0)
    (fun h => if ¬ narrow A s h then (1:ℝ) else 0) T [] (by
      intro z _
      by_cases b : narrow A s z <;> simp [b])
  linarith

private theorem actual_narrow (A : TightMW.Board n) {s η : ℝ} {k d B : ℕ}
    (hs : 0<s) (hs1 : s≤1) (hη : η=s/8) (he : 0≤η) (hk : 0<k) (hT : 0<B*k)
    (ht : 128*Real.log (6*(2*(n:ℝ))^2)/s^2 ≤ ((B*k:ℕ):ℝ))
    (hp : 2*((B*k:ℕ):ℝ)*(1-1/(1+η)^k)^d ≤ 1/12) :
    let E := {z : TightProbability.Tape (B*k) d |
      narrow A s (TightOuter.outer A η he k d (tapeAt z) B)}
    MeasurableSet E ∧ 5/6 ≤ (TightProbability.outerLaw (B*k) d).real E := by
  have base : 1 ≤ (1+η)^k := one_le_pow₀ (by linarith)
  have nonneg : 0 ≤ 1-1/(1+η)^k := sub_nonneg.mpr ((div_le_one (by positivity)).mpr base)
  let δ := (1-1/(1+η)^k)^d
  have cmp := TightTape.event_bound (TightProbability.pairLaw d) A he
    (show 0 ≤ 2*δ by dsimp only [δ]; positivity) (B*k) (TightFlat.sample A η he k d)
    (narrow A s)
    (fun t h v => (TightProbability.sample_bound A η he hk t h v).1)
    (fun t _ h _ v => (TightProbability.sample_bound A η he hk t h v).2)
  let E := {z : TightProbability.Tape (B*k) d |
    narrow A s (TightOuter.outer A η he k d (tapeAt z) B)}
  have eqset : {z : TightProbability.Tape (B*k) d | narrow A s
        (Upper.VaryingSeed.run (TightFlat.sample A η he k d) (fun _ h v => v::h) (B*k) 0 [] z)} = E := by
    ext z
    change narrow A s (Upper.VaryingSeed.run (TightFlat.sample A η he k d)
      TightFlat.appendMove (B*k) 0 [] z) ↔ narrow A s (TightOuter.outer A η he k d (tapeAt z) B)
    rw [FrontPrivatePath.run_eq_forward,TightFlat.outer_eq A η he hk]
    rfl
  rw [eqset] at cmp
  refine ⟨cmp.1, ?_⟩
  have hi := ideal A hs hs1 hη (B*k) hT ht
  have loss := cmp.2
  change _ ≤ (TightProbability.outerLaw (B*k) d).real E at loss
  change 2*((B*k:ℕ):ℝ)*δ ≤ _ at hp
  change 5/6 ≤ (TightProbability.outerLaw (B*k) d).real E
  linarith only [hi,loss,hp]

/-- The stage's private law, query rule, and public-record decoder all
precede the input quantifier. The interval is informative with probability
at least 5/6 and valid on every random tape. -/
def Available (n : ℕ) [NeZero n] (s : ℝ) (R Q : ℕ) : Prop :=
  ∃ (Ω : Type) (m : MeasurableSpace Ω), letI := m
    ∃ μ : Measure Ω, IsProbabilityMeasure μ ∧
      ∃ (ask : Ω → Rule (Cell n) ℚ) (out : Ω → Transcript (Cell n) ℚ → ℝ × ℝ),
        ∀ A : MatrixInput n, Allowed .binary A →
          let I := fun z => out z (observe ask R A z)
          let val := gameValue (fun i j => (A i j : ℝ))
          let E := {z | (I z).2 - (I z).1 ≤ s}
          (∀ z, queryCount (observe ask R A z) ≤ Q ∧ (I z).1 ≤ val ∧ val ≤ (I z).2) ∧
            MeasurableSet E ∧ 5/6 ≤ μ.real E

theorem finite (s η : ℝ) (hs : 0<s) (hs1 : s≤1) (hη : η=s/8)
    (B k d : ℕ) (hB : 0<B) (hk : 0<k) (hd : 0<d)
    (ht : 128*Real.log (6*(2*(n:ℝ))^2)/s^2 ≤ ((B*k:ℕ):ℝ))
    (hp : 2*((B*k:ℕ):ℝ)*(1-1/(1+η)^k)^d ≤ 1/12) :
    Available n s (2*B) (min (n^2) (B*((k*d)^2+2*n*k))) := by
  have he : 0 ≤ η := by rw [hη]; positivity
  have hT := Nat.mul_pos hB hk
  let Tape := TightProbability.Tape (B*k) d
  let K (u : Tape) := TightImplemented.kernel n η he k d (tapeAt u)
  let ask (u : Tape) := TightCross.rule (K u)
  let out (u : Tape) (tr : Transcript (Cell n) ℚ) := endpoints (TightCross.readout (K u) B tr)
  refine ⟨Tape,inferInstance,TightProbability.outerLaw (B*k) d,inferInstance,ask,out,?_⟩
  intro A hA
  let H (u : Tape) := TightOuter.outer (TightActualBinary.bits A) η he k d (tapeAt u) B
  have board_eq : TightBlock.bitBoard (fun p => A p.1 p.2) = TightActualBinary.bits A := by
    funext i j
    by_cases hij : A i j = 1 <;> simp [TightBlock.bitBoard,TightActualBinary.bits,hij]
  have read (u : Tape) :
      out u (observe ask (2*B) A u) = endpoints (TightState.fromHist (TightActualBinary.bits A) (H u)) := by
    apply congrArg endpoints
    simpa only [observe, ask, K, H, board_eq] using
      (TightImplemented.actual (fun p => A p.1 p.2) η he k d hd (tapeAt u) B).2.2
  constructor
  · intro u
    constructor
    · simpa only [sq,observe,ask,K] using
        (TightImplemented.actual (fun p => A p.1 p.2) η he k d hd (tapeAt u) B).2.1
    · dsimp only
      rw [read, ← TightActualBinary.real_bits A hA]
      have hlen := TightOuter.outer_length (TightActualBinary.bits A) η he k d (tapeAt u) B
      have hpos : 0 < (H u).length := hlen.symm ▸ hT
      have bounds := interval (TightActualBinary.bits A) (H u) hpos
      exact bounds_value bounds.1 bounds.2
  · have heq : {u : Tape | (out u (observe ask (2*B) A u)).2 - (out u (observe ask (2*B) A u)).1 ≤ s} =
        {u | narrow (TightActualBinary.bits A) s (H u)} := by
      ext u
      change _ - _ ≤ s ↔ _
      rw [read]
      rfl
    exact heq.symm ▸ actual_narrow (TightActualBinary.bits A) hs hs1 hη he hk hT ht hp

private theorem full (s : ℝ) (hs : 0 ≤ s) : Available n s 1 (n^2) := by
  let plan (_ : Cell n → ℚ) (_ : ℕ) : List (Cell n) := Finset.univ.toList
  let v (a : Cell n → ℚ) := gameValue fun i j => (a (i,j) : ℝ)
  have causal : Upper.CausalCompiler.Causal (fun _ => True) plan v 1 := by
    constructor
    · intros; rfl
    · intro a b _ _ hagree
      have exactBoard : a = b := by
        funext p
        exact hagree 0 (by decide) p (by simp [plan])
      rw [exactBoard]
  let ask : Unit → Rule (Cell n) ℚ := fun _ => Upper.CausalCompiler.queryRule (fun _ => True) plan
  let estimate := Upper.CausalCompiler.readOutput 0 (fun _ => True) plan v 1
  let out (_ : Unit) (tr : Transcript (Cell n) ℚ) := (estimate tr, estimate tr)
  refine ⟨Unit,inferInstance,Measure.dirac (),inferInstance,ask,out,?_⟩
  intro A _
  let M : Cell n → ℚ := fun p => A p.1 p.2
  have exactVal (u : Unit) : estimate (observe ask 1 A u) = v M :=
    Upper.CausalCompiler.compiled_output causal M trivial (0:ℝ)
  constructor
  · intro u
    constructor
    · change queryCount (run (Upper.CausalCompiler.queryRule _ _) (fun _ => M) 1) ≤ _
      rw [Upper.CausalCompiler.compiled_cost causal M trivial]
      simp [plan,pow_two]
    · change estimate (observe ask 1 A u) ≤ v M ∧ v M ≤ estimate (observe ask 1 A u)
      exact ⟨(exactVal u).le, (exactVal u).ge⟩
  · have all : {u : Unit | (out u (observe ask 1 A u)).2 - (out u (observe ask 1 A u)).1 ≤ s} = Set.univ :=
      Set.eq_univ_of_forall (fun _ => by simpa only [Set.mem_ofPred_eq,out,sub_self] using hs)
    change MeasurableSet _ ∧ 5/6 ≤ (Measure.dirac ()).real _
    rw [all]
    exact ⟨MeasurableSet.univ,by norm_num⟩

/-- A single threshold in the dimension works for every target width,
including every stage selected by a public denominator cap. -/
theorem uniform :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ s : ℝ, 0<s → s≤1 →
      ∃ R Q : ℕ, (∀ [NeZero n], Available n s R Q) ∧
        (R:ℝ) ≤ 2050/s ∧ (Q:ℝ) ≤ min ((n:ℝ)^2) (6150*n*Real.log n/s^2) := by
  apply TightValueBounds.assemble (fun n s R Q => ∀ [NeZero n], Available n s R Q)
  · intro n _ s hs nz
    exact full s hs
  · intro n hn hx s hs hs1 nz
    obtain ⟨hk,hB,_,_,ht⟩ := TightGeneralParams.finite hn hx hs hs1
    obtain ⟨hd,hp⟩ := TightGeometric.tail_actual hn hx hs hs1
    obtain ⟨Ω,m,μ,pr,ask,out,h⟩ := finite (n:=n) s (s/8) hs hs1 rfl
      (TightGeneralParams.blocks s) (TightGeneralParams.width n s)
      (TightGeneralParams.draws n s) hB hk hd ht hp
    refine ⟨Ω,m,μ,pr,ask,out,?_⟩
    intro A hA
    have stage := h A hA
    exact ⟨fun u => ⟨(stage.1 u).1.trans (min_le_right _ _),(stage.1 u).2⟩,stage.2⟩

#print axioms finite
#print axioms uniform
end
end Paper01.FareyTightStage
