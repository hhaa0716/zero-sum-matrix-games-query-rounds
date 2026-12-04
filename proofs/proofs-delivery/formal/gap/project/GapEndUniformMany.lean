import GapEndUniformPhase
import GapEndPhaseManyCore
import GapEndFinitePhase

/-! Realization of the entire outer kernel on a finite, input-independent
product of independent uniform seeds. At phase r the algorithm consumes
coordinate r; no hypotheses on the queried board enter the tape law. -/
namespace Paper01.GapEndUniform
open MeasureTheory GapEnd GapEndPhaseRun GapEndFinitePhase Upper
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} [NeZero n]

def manyDraw (A : Board n) (t : ℝ) (T m B : ℕ) :
    (H : ℕ) → Hist n → (Fin H → Fin B → Raw) → Hist n
  | 0,g,_ => g
  | H+1,g,z =>
    let p := runDraw A t g T m B [] (z 0)
    manyDraw A t T m B H (p++g) (fun j => z j.succ)

private theorem run_len (A : Board n) (t : ℝ) (anchor : Hist n) (T m : ℕ)
    (b : ℕ) (h : Hist n) (z : Fin b → Raw) :
    (runDraw A t anchor T m b h z).length ≤ h.length + b := by
  induction b generalizing h with
  | zero => simp [runDraw]
  | succ b ih =>
    let u := nextDraw A t anchor T m h (z 0)
    have h₁ : u.length ≤ h.length+1 := by
      dsimp only [u,nextDraw,stopAdvance]
      split
      · omega
      · rw [length_advance]
        split <;> omega
    exact (ih u (fun j => z j.succ)).trans (by omega)

private def codeSample (A : Board n) (t : ℝ) (T m B : ℕ) (_r : ℕ)
    (g : Hist n) (z : Fin B → Raw) : Code n B := pack B (runDraw A t g T m B [] z)

private def codeStep (B : ℕ) (_r : ℕ) (g : Hist n) (s : Code n B) : Hist n := unpack s ++ g

private def codeW (A : Board n) (t : ℝ) (T m B : ℕ) (_r : ℕ) (g : Hist n)
    (s : Code n B) : ℝ := phaseMean A t g T m (fun hp => if pack B hp = s then 1 else 0) B []

private theorem run_many (A : Board n) (t : ℝ) (T m B H r : ℕ)
    (g : Hist n) (z : Fin H → Fin B → Raw) :
    UniformTree.run (codeSample A t T m B) (codeStep B) H r g z = manyDraw A t T m B H g z := by
  induction H generalizing r g with
  | zero => rfl
  | succ H ih =>
    simp only [UniformTree.run,manyDraw,ih,codeStep,codeSample]
    have hl : (runDraw A t g T m B [] (z 0)).length ≤ B := by
      simpa only [List.length_nil,zero_add] using (run_len A t g T m B [] (z 0))
    rw [unpack_pack B _ hl]

private theorem prob_many (A : Board n) (t : ℝ) (T m B : ℕ) (E : Hist n → Prop)
    (H r : ℕ) (g : Hist n) :
    TrialTree.probability (codeW A t T m B) (codeStep B) E H r g =
      GapEndPhaseMany.many A t T m B H (fun h => if E h then 1 else 0) g := by
  induction H generalizing r g with
  | zero => rfl
  | succ H ih =>
    simp only [TrialTree.probability,ih,GapEndPhaseMany.many_succ,codeStep,codeW]
    exact (finite_sum A t g T m B
      (fun u => GapEndPhaseMany.many A t T m B H (fun h => if E h then 1 else 0) (u++g))
      B [] (by simp)).symm

/-- Every terminal event, including failure or early certification, is
measurable on the actual tape and has the stated finite-kernel mass. -/
theorem many_event_law (A : Board n) (t : ℝ) (ht : 0 ≤ t) (ht' : t < 1)
    (hA : ∀ i j, 0 ≤ A i j) (T m B H : ℕ) (g : Hist n) (event : Hist n → Prop) :
    MeasurableSet {z | event (manyDraw A t T m B H g z)} ∧
    (Measure.pi (fun _ : Fin H => Measure.pi (fun _ : Fin B => rawLaw))).real
      {z | event (manyDraw A t T m B H g z)} =
      GapEndPhaseMany.many A t T m B H (fun h => if event h then 1 else 0) g := by
  have res := UniformTree.event_law (Measure.pi (fun _ : Fin B => rawLaw)) (codeW A t T m B)
    (codeSample A t T m B) (codeStep B) event
    (fun _ u s => (phase_event_law A t ht ht' hA u T m B [] (fun p => pack B p=s)).1)
    (fun _ u s => by
      have hc := (phase_event_law A t ht ht' hA u T m B [] (fun p => pack B p=s)).2
      refine hc.trans ?_
      unfold codeW
      congr 1
      funext p
      by_cases eq : pack B p = s <;> simp [eq])
    H 0 g
  simpa only [run_many,prob_many] using res

#print axioms many_event_law
end
end Paper01.GapEndUniform
