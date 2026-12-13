import FrontUpperMain

/- Decision measurability for the exact GridFirst witness. The proof also
   treats histories which the witness cannot generate on any rational board. -/
namespace Unified.DecisionAudit
open Paper01 Paper01.Adaptive Paper01.Upper.CausalCompiler Paper01.Upper.CachedCompiler
open Paper01.FrontGridExecution Paper01.FrontHistPolicy Paper01.FrontPrivatePath
open BinaryReduction BinaryReduction.FrontTwoBatch MeasureTheory
noncomputable section

private def Discrete {Ω X : Type} [MeasurableSpace Ω] (f : Ω → X) : Prop :=
  ∀ p : X → Prop, MeasurableSet {w | p (f w)}

private theorem zip {Ω X Y Z : Type} [MeasurableSpace Ω] [Countable X]
    {f : Ω → X} {g : Ω → Y} (a : Discrete f) (b : Discrete g) (F : X → Y → Z) :
    Discrete (fun z => F (f z) (g z)) := by
  intro p
  have eq : {z | p (F (f z) (g z))} =
      ⋃ x : X, {z | f z = x} ∩ {z | p (F x (g z))} := by
    ext z
    simp
  rw [eq]
  exact MeasurableSet.iUnion (fun x => (a (· = x)).inter (b (fun y => p (F x y))))

/-- Paste the decisions on all realizable histories. A constant decision
    handles the measurable complement of their countable union. -/
private theorem pasteBoards {Ω X I : Type} [MeasurableSpace Ω] [Countable I]
    (U : I → Set Ω) (V : I → Ω → X) (F : Ω → X) (d : X)
    (hm : ∀ i, MeasurableSet (U i)) (hv : ∀ i, Discrete (V i))
    (on : ∀ i z, z ∈ U i → F z = V i z)
    (off : ∀ z, (∀ i, z ∉ U i) → F z = d) : Discrete F := by
  intro p
  let W := ⋃ i, U i ∩ {z | p (V i z)}
  have hW : MeasurableSet W :=
    MeasurableSet.iUnion (fun i => (hm i).inter (hv i p))
  have eq : {z | p (F z)} = W ∪ ((⋃ i, U i)ᶜ ∩ { _z : Ω | p d }) := by
    ext z
    simp only [W, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_compl_iff, not_exists]
    constructor
    · intro h
      by_cases e : ∃ i, z ∈ U i
      · obtain ⟨i,hi⟩ := e
        exact Or.inl ⟨i,hi,(on i z hi) ▸ h⟩
      · have hz := not_exists.mp e
        exact Or.inr ⟨hz,(off z hz) ▸ h⟩
    · rintro (⟨i,hi,h⟩|⟨h0,h⟩)
      · rwa [on i z hi]
      · rwa [off z h0]
  rw [eq]
  apply hW.union
  apply (MeasurableSet.iUnion hm).compl.inter
  by_cases h : p d <;> simp [h]

variable {n d k : ℕ} [NeZero n] (P : Params d k) (l M T : ℕ)
private abbrev pol (z : Tape T) := policy (n:=n) P l (tapeAt z) (threshold M)
private abbrev rawPlan (z : Tape T) :=
  CrossOracleCompiler.plan (cells (pol (n:=n) P l M T z))
private abbrev paidPlan (z : Tape T) := cached (rawPlan (n:=n) P l M T z)

private theorem raw (A : FrontTwoBatch.Board n) (u : ℕ) :
    Discrete (fun z : Tape T => rawPlan P l M T z A u) := by
  classical
  let f (z : Tape T) := cells (pol P l M T z) A u
  intro p
  apply readout_measurable f (Set.toFinite _) _ (fun s => p s.toList)
  intro s
  have eq : {z | f z = s} = ⋂ c : Cell n, {z | c ∈ f z ↔ c ∈ s} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact Finset.ext_iff
  rw [eq]
  apply MeasurableSet.iInter
  intro c
  have m : MeasurableSet {z | c ∈ f z} := FrontHistCost.hit_measurable P l (threshold M) A T u c
  by_cases h : c ∈ s
  · simpa only [h, iff_true] using m
  · simpa only [h, iff_false, Set.compl_ofPred] using m.compl

private theorem past (A : FrontTwoBatch.Board n) (u : ℕ) :
    Discrete (fun z : Tape T => seen (rawPlan P l M T z) A u) := by
  induction u with
  | zero =>
    intro p
    by_cases h : p ∅ <;> simp [seen,h]
  | succ u ih =>
    exact zip ih (raw P l M T A u) (fun s xs => s ∪ xs.toFinset)

private theorem paid (A : FrontTwoBatch.Board n) (u : ℕ) :
    Discrete (fun z : Tape T => paidPlan P l M T z A u) :=
  zip (raw P l M T A u) (past P l M T A u) (fun xs s => (xs.toFinset \ s).toList)

private theorem records (A : FrontTwoBatch.Board n) (u : ℕ) :
    Discrete (fun z : Tape T => rounds (paidPlan P l M T z) A u) := by
  induction u with
  | zero =>
    intro p
    by_cases h : p [] <;> simp [rounds,h]
  | succ u ih =>
    exact zip (paid P l M T A u) ih (fun xs r => xs.map (fun c => (c,A c)) :: r)

theorem transcript_event (A : FrontTwoBatch.Board n) (u : ℕ)
    (p : Transcript (Cell n) ℚ → Prop) :
    MeasurableSet {z : Tape T | p (run (rule P l M T z) (fun _ => A) u)} := by
  have eq (z : Tape T) : run (rule P l M T z) (fun _ => A) u =
      rounds (paidPlan P l M T z) A u :=
    compiled_rounds (cached_causal (FrontTwoBatch.causal (pol P l M T z) u)) A trivial (by omega)
  simp only [eq]
  exact records P l M T A u p

theorem decision_event (u : ℕ) (h : Transcript (Cell n) ℚ) (p : List (Cell n) → Prop) :
    MeasurableSet {z : Tape T | p (rule P l M T z u h)} := by
  let F (z : Tape T) := rule P l M T z u h
  let U (A : FrontTwoBatch.Board n) := {z : Tape T | rounds (paidPlan P l M T z) A u = h}
  let V (A : FrontTwoBatch.Board n) (z : Tape T) := paidPlan P l M T z A u
  suffices Discrete F from this p
  refine pasteBoards U V F [] (fun A => records P l M T A u (· = h))
    (fun A => paid P l M T A u) ?_ ?_
  · intro A z hz
    change rounds (paidPlan P l M T z) A u = h at hz
    change queryRule (fun _ => True) (paidPlan P l M T z) u h = _
    unfold queryRule
    split
    · next e =>
        exact (cached_causal (FrontTwoBatch.causal (pol P l M T z) (u+1))).next
          e.choose A trivial trivial u (by omega)
          (agreement_of_same_record (e.choose_spec.2.trans hz.symm))
    · next e => exact False.elim (e ⟨A,trivial,hz⟩)
  · intro z hz
    change queryRule (fun _ => True) (paidPlan (n:=n) P l M T z) u h = _
    unfold queryRule
    split
    · next e => exact False.elim (hz e.choose e.choose_spec.2)
    · rfl

theorem output_event (h : Transcript (Cell n) ℚ)
    (p : Upper.IntervalSolver.State (Fin n) (Fin n) → Prop) :
    MeasurableSet {z : Tape T | p (out P l M T z h)} := by
  let F (z : Tape T) := out P l M T z h
  let U (A : FrontTwoBatch.Board n) := {z : Tape T | transcript P l M T A z = h}
  let V (A : FrontTwoBatch.Board n) (z : Tape T) := out P l M T z (transcript P l M T A z)
  let dflt := finishHist M T P.e (fun _ => FrontHistory.empty n)
  suffices Discrete F from this p
  refine pasteBoards U V F dflt (fun A => transcript_event P l M T A (2*T) (· = h))
    (fun A => out_measurable P l M T A) ?_ ?_
  · intro A z hz
    exact congrArg (out P l M T z) (Eq.symm hz)
  · intro z hz
    have imp (A : FrontTwoBatch.Board n) : rounds (paidPlan P l M T z) A (2*T) ≠ h := by
      intro e
      apply hz A
      exact (compiled_rounds (cached_causal (FrontTwoBatch.causal (pol P l M T z) T))
        A trivial (le_refl (2*T))).trans e
    unfold F out decode readOutput
    split
    · next e => exact False.elim (imp e.choose e.choose_spec.2)
    · rfl

#print axioms output_event
#print axioms transcript_event
#print axioms decision_event
end
end Unified.DecisionAudit

