import GapExecProtocol
import GapTierMeas
import DiagFine

/-! A window of concurrent threshold tests. All tests use a common fine
tape and receive the coarse interval solely from the first-stage transcript.
The input does not enter either the rule or the scalar decoder. -/
namespace Paper01.GapTierWindow
open MeasureTheory Finset Adaptive ValueQueryModel Upper Upper.IntervalSolver
open BinaryReduction WholeWindow FrontTwoBatch FrontHistory FrontHistLocal FrontPrivatePath
open GapExecProtocol
noncomputable section

variable {n d l k : ℕ} [NeZero n]
abbrev Tape (T : ℕ) := Fin T → GapExecDraw.Seed
abbrev law (T : ℕ) := Measure.pi (fun _ : Fin T => GapExecDraw.law)

def rule (C : Centers n) (L : Solver n d l) (hk : 0<k) (M T : ℕ)
    (u c : ℝ) (z : Tape T) : Rule (Cell n) ℚ :=
  ask (policy C L hk (DiagWindowDecode.grid (c-u/2) (c+u/2) M) (tapeAt z))

def out (C : Centers n) (L : Solver n d l) (hk : 0<k) (M T : ℕ)
    (u c e : ℝ) (z : Tape T) (tr : Transcript (Cell n) ℚ) : ℝ :=
  DiagWindowExecution.finishHist M T (c-u/2) (c+u/2) e
    (decode (policy C L hk (DiagWindowDecode.grid (c-u/2) (c+u/2) M) (tapeAt z)) T tr)

abbrev tr (C : Centers n) (L : Solver n d l) (hk : 0<k) (M T : ℕ)
    (u c : ℝ) (A : Board n) (z : Tape T) :=
  Adaptive.run (rule C L hk M T u c z) (fun _ => A) (2*T)

theorem out_eq (C : Centers n) (L : Solver n d l) (hk : 0<k) (M T : ℕ)
    (u c e : ℝ) (A : Board n) (z : Tape T) :
    out C L hk M T u c e z (tr C L hk M T u c A z) =
    DiagWindowExecution.finishHist M T (c-u/2) (c+u/2) e
      (fun i => history C L hk A (DiagWindowDecode.grid (c-u/2) (c+u/2) M i) (tapeAt z) T) := by
  apply congrArg (DiagWindowExecution.finishHist M T (c-u/2) (c+u/2) e)
  exact funext (fun i => ((actual C L hk _ (tapeAt z) A T).2.2 i).1)

theorem bounds (C : Centers n) (L : Solver n d l) (hk : 0<k) (M T : ℕ)
    (u c e s : ℝ) (A : MatrixInput n) (hA : Allowed .binary A) (hM : 0<M) (he : 0≤e)
    (hprec : u / (M:ℝ)+2*e ≤ s)
    (each : ∀ v : ℝ, 1-1/(12*((M:ℝ)+1)) ≤
      VaryingTree.probability (weight C L (fun p => A p.1 p.2) v)
        (step hk (fun p => A p.1 p.2)) (fun h =>
          FrontGrid.Good (fun i j => (A i j:ℝ)) v e (output h T v e)) T 0 (empty n)) :
    let r := observe (rule C L hk M T u c) (2*T) A
    let v := gameValue (fun i j => (A i j:ℝ))
    Measurable (fun z => queryCount (r z)) ∧
    (∀ z, queryCount (r z) ≤ budget n (M+1) d l k T) ∧
    (∀ p : ℝ → Prop, MeasurableSet {z | p (out C L hk M T u c e z (r z))}) ∧
    (|c-v| ≤ u/2 → (11/12:ℝ) ≤ (law T).real {z | |out C L hk M T u c e z (r z)-v| ≤ s/2}) := by
  dsimp only
  let board : Board n := fun p => A p.1 p.2
  let lo := c-u/2
  let hi := c+u/2
  let vs := DiagWindowDecode.grid lo hi M
  let histories (i : Fin (M+1)) (z : Tape T) := history C L hk board (vs i) (tapeAt z) T
  let event (v : ℝ) (h : Hist n) := FrontGrid.Good (mat board) v e (output h T v e)
  have stats (v : ℝ) (f : Hist n → Prop) := event_law C L hk board v T f
  have unit (i j : Fin n) : mat board i j ∈ Set.Icc (0:ℝ) 1 := by
    obtain ⟨lb,ub⟩ := allowed_bounded hA i j
    change (0:ℝ) ≤ (A i j : ℝ) ∧ (A i j : ℝ) ≤ 1
    exact ⟨by exact_mod_cast lb,by exact_mod_cast ub⟩
  refine ⟨GapTierMeas.paid_measurable C L hk vs board T,
    fun z => (actual C L hk vs (tapeAt z) board T).2.1, ?_, ?_⟩
  · intro p
    change MeasurableSet {z | p (out C L hk M T u c e z (tr C L hk M T u c board z))}
    simp only [out_eq]
    apply joint_measurable histories _ _ (fun h => p (DiagWindowExecution.finishHist M T lo hi e h))
    · intro i
      exact finite_range (S:=fun _ => Record n d l k) (sample C L board (vs i))
        (step hk board) (empty n) T T
    · exact fun i h => (stats (vs i) (fun q => q=h)).1
  · intro ready
    change |c-gameValue (mat board)| ≤ u/2 at ready
    obtain ⟨left,right⟩ := abs_le.mp ready
    have low : lo ≤ gameValue (mat board) := by dsimp only [lo]; linarith
    have high : gameValue (mat board) ≤ hi := by dsimp only [hi]; linarith
    let E (i : Fin (M+1)) : Set (Tape T) := {z | event (vs i) (histories i z)}
    let δ : ℝ := 1/(12*((M:ℝ)+1))
    have m (i : Fin (M+1)) : MeasurableSet (E i) := (stats (vs i) (event (vs i))).1
    have prob (i : Fin (M+1)) : 1-δ ≤ (law T).real (E i) :=
      (each (vs i)).trans_eq (stats (vs i) (event (vs i))).2.symm
    have allwin := FrontGridProbability.simultaneous (law T) E (fun _ => δ) m prob
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at allwin
    have conf : (11/12:ℝ) ≤ 1-((M:ℝ)+1)*δ := by
      have hp : (M:ℝ)+1 ≠ 0 := by positivity
      have share : ((M:ℝ)+1)*δ = 1/12 := by
        dsimp only [δ]
        field_simp [hp]
      rw [share]
      norm_num
    apply (conf.trans allwin).trans (measureReal_mono ?_)
    intro z hz
    change |out C L hk M T u c e z (tr C L hk M T u c board z)-gameValue (mat board)| ≤ s/2
    rw [out_eq]
    have bound := DiagWindowDecode.finish_correct unit (FrontHistory.pure n) (FrontHistory.pure n)
      hM low high he (fun i => output (histories i z) T (vs i) e) hz
    have eq : (hi-lo)/(2*(M:ℝ)) = (u/(M:ℝ))/2 := by dsimp only [hi,lo]; ring
    rw [eq] at bound
    exact bound.trans (by linarith only [hprec])

#print axioms bounds
end
end Paper01.GapTierWindow
