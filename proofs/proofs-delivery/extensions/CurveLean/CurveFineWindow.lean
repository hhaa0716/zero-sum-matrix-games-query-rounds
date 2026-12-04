import GapTierWindow

/-! Reconstruct all threshold certificates from the actual query record.
Any deterministic readout of this vector is measurable on the fine tape.
All entries and all thresholds count towards the same pathwise budget. -/
namespace Paper01.CurveFineWindow
open MeasureTheory Finset Adaptive ValueQueryModel Upper Upper.IntervalSolver
open BinaryReduction WholeWindow FrontTwoBatch FrontHistory FrontHistLocal FrontPrivatePath
open GapExecProtocol
noncomputable section
variable {n d l k : ℕ} [NeZero n]

def read {Z : Type*} (C : Centers n) (L : Solver n d l) (hk : 0<k) (M T : ℕ)
    (u c e : ℝ) (finish : (Fin (M+1) → Reply (Fin n) (Fin n)) → Z)
    (z : GapTierWindow.Tape T) (rec : Transcript (Cell n) ℚ) : Z :=
  let vs := DiagWindowDecode.grid (c-u/2) (c+u/2) M
  let h := decode (policy C L hk vs (tapeAt z)) T rec
  finish (fun i => output (h i) T (vs i) e)

theorem read_eq {Z : Type*} (C : Centers n) (L : Solver n d l) (hk : 0<k) (M T : ℕ)
    (u c e : ℝ) (finish : (Fin (M+1) → Reply (Fin n) (Fin n)) → Z)
    (A : Board n) (z : GapTierWindow.Tape T) :
    let vs := DiagWindowDecode.grid (c-u/2) (c+u/2) M
    read C L hk M T u c e finish z (GapTierWindow.tr C L hk M T u c A z) =
      finish (fun i => output (history C L hk A (vs i) (tapeAt z) T) T (vs i) e) := by
  dsimp only [read]
  apply congrArg finish
  funext i
  exact congrArg (fun h => output h T _ e) (((actual C L hk _ (tapeAt z) A T).2.2 i).1)

theorem bounds {Z : Type*} (C : Centers n) (L : Solver n d l) (hk : 0<k) (M T : ℕ)
    (u c e : ℝ) (A : MatrixInput n) (finish : (Fin (M+1) → Reply (Fin n) (Fin n)) → Z)
    (ok : Z → Prop) (ready : Prop)
    (each : ∀ v : ℝ, 1-1/(12*((M:ℝ)+1)) ≤
       VaryingTree.probability (weight C L (fun ij => A ij.1 ij.2) v)
         (step hk (fun ij => A ij.1 ij.2))
         (fun h => FrontGrid.Good (fun i j => (A i j:ℝ)) v e (output h T v e)) T 0 (empty n))
    (sound : ready → ∀ r : Fin (M+1) → Reply (Fin n) (Fin n),
      (∀ i, FrontGrid.Good (fun i j => (A i j:ℝ))
        (DiagWindowDecode.grid (c-u/2) (c+u/2) M i) e (r i)) → ok (finish r)) :
    let r := observe (GapTierWindow.rule C L hk M T u c) (2*T) A
    let val := fun z => read C L hk M T u c e finish z (r z)
    Measurable (fun z => queryCount (r z)) ∧
    (∀ z, queryCount (r z) ≤ budget n (M+1) d l k T) ∧
    (∀ p : Z → Prop, MeasurableSet {z | p (val z)}) ∧
    (ready → (11/12:ℝ) ≤ (GapTierWindow.law T).real {z | ok (val z)}) := by
  dsimp only
  let board : Board n := fun p => A p.1 p.2
  let vs := DiagWindowDecode.grid (c-u/2) (c+u/2) M
  let histories (i : Fin (M+1)) (z : GapTierWindow.Tape T) := history C L hk board (vs i) (tapeAt z) T
  let event (v : ℝ) (h : Hist n) := FrontGrid.Good (mat board) v e (output h T v e)
  have stats (v : ℝ) (f : Hist n → Prop) := event_law C L hk board v T f
  have reads (z : GapTierWindow.Tape T) :
      read C L hk M T u c e finish z (observe (GapTierWindow.rule C L hk M T u c) (2*T) A z) =
        finish (fun i => output (histories i z) T (vs i) e) :=
    read_eq C L hk M T u c e finish board z
  refine ⟨GapTierMeas.paid_measurable C L hk vs board T,
    fun z => (actual C L hk vs (tapeAt z) board T).2.1, ?_, ?_⟩
  · intro p
    simp only [reads]
    apply joint_measurable histories _ _
      (fun (h : Fin (M+1) → Hist n) => p (finish (fun i => output (h i) T (vs i) e)))
    · intro i
      exact finite_range (S:=fun _ => Record n d l k) (sample C L board (vs i))
        (step hk board) (empty n) T T
    · exact fun i h => (stats (vs i) (fun q => q=h)).1
  · intro pilot
    let E (i : Fin (M+1)) : Set (GapTierWindow.Tape T) := {z | event (vs i) (histories i z)}
    let δ : ℝ := 1/(12*((M:ℝ)+1))
    have m (i : Fin (M+1)) : MeasurableSet (E i) := (stats (vs i) (event (vs i))).1
    have prob (i : Fin (M+1)) : 1-δ ≤ (GapTierWindow.law T).real (E i) :=
      (each (vs i)).trans_eq (stats (vs i) (event (vs i))).2.symm
    have allwin := FrontGridProbability.simultaneous (GapTierWindow.law T) E (fun _ => δ) m prob
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at allwin
    have conf : (11/12:ℝ) ≤ 1-((M:ℝ)+1)*δ := by
      have hp : (M:ℝ)+1 ≠ 0 := by positivity
      have share : ((M:ℝ)+1)*δ = 1/12 := by dsimp only [δ]; field_simp [hp]
      rw [share]
      norm_num
    apply (conf.trans allwin).trans (measureReal_mono ?_)
    intro z hz
    change ok (read C L hk M T u c e finish z _)
    rw [reads]
    exact sound pilot _ hz

#print axioms bounds
end
end Paper01.CurveFineWindow
