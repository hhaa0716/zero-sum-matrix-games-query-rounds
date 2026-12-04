import GapEndUniformBridge
import GapEndPhaseRun
import UniformTree

namespace Paper01.GapEndUniform
open MeasureTheory GapEnd GapEndPhaseRun Upper
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} [NeZero n]

def stopAdvance (anchor : Hist n) (T m : ℕ) (hp : Hist n)
    (o : Option (Fin n × Fin n)) : Hist n :=
  if m ≤ hp.length ∨ T ≤ hp.length + anchor.length then hp else advance hp o

def nextDraw (A : Board n) (t : ℝ) (anchor : Hist n) (T m : ℕ) (hp : Hist n) (z : Raw) : Hist n :=
  stopAdvance anchor T m hp (propose A t anchor hp z)

def runDraw (A : Board n) (t : ℝ) (anchor : Hist n) (T m : ℕ) :
    (b : ℕ) → Hist n → (Fin b → Raw) → Hist n
  | 0,hp,_ => hp
  | b+1,hp,z => runDraw A t anchor T m b (nextDraw A t anchor T m hp (z 0)) (fun j => z j.succ)

private theorem eq_run (A : Board n) (t : ℝ) (anchor : Hist n) (T m b k : ℕ)
    (hp : Hist n) (z : Fin b → Raw) :
    UniformTree.run (fun _ h => propose A t anchor h) (fun _ => stopAdvance anchor T m)
        b k hp z = runDraw A t anchor T m b hp z := by
  induction b generalizing k hp with
  | zero => rfl
  | succ b ih => exact ih _ _ _

omit [NeZero n] in
private theorem padded (A : Board n) (t : ℝ) (anchor : Hist n) (T m : ℕ)
    (f : Hist n → ℝ) (b : ℕ) (hp : Hist n)
    (hh : m ≤ hp.length ∨ T ≤ hp.length + anchor.length) : phaseMean A t anchor T m f b hp = f hp := by
  cases b with
  | zero => rfl
  | succ b => simp only [phaseMean,if_pos hh]

private theorem eq_prob (A : Board n) (t : ℝ) (anchor : Hist n) (T m : ℕ)
    (event : Hist n → Prop) (b k : ℕ) (hp : Hist n) :
    TrialTree.probability (fun _ h => GapEndProposal.mass A t anchor h)
        (fun _ => stopAdvance anchor T m) event b k hp =
      phaseMean A t anchor T m (fun h => if event h then 1 else 0) b hp := by
  induction b generalizing k hp with
  | zero => rfl
  | succ b ih =>
    simp only [TrialTree.probability,ih,phaseMean]
    by_cases hh : m ≤ hp.length ∨ T ≤ hp.length + anchor.length
    · simp only [stopAdvance,if_pos hh,padded _ _ _ _ _ _ _ _ hh,←Finset.sum_mul,
        GapEndProposal.total,one_mul]
    · simp only [stopAdvance,if_neg hh]

theorem phase_event_law (A : Board n) (t : ℝ) (ht : 0 ≤ t) (ht' : t < 1)
    (hA : ∀ i j, 0 ≤ A i j) (anchor : Hist n) (T m b : ℕ) (hp : Hist n) (event : Hist n → Prop) :
    MeasurableSet {z | event (runDraw A t anchor T m b hp z)} ∧
    (Measure.pi (fun _ : Fin b => rawLaw)).real {z | event (runDraw A t anchor T m b hp z)} =
      phaseMean A t anchor T m (fun h => if event h then 1 else 0) b hp := by
  have h := UniformTree.event_law rawLaw (fun _ u => GapEndProposal.mass A t anchor u)
    (fun _ u => propose A t anchor u) (fun _ => stopAdvance anchor T m) event
    (fun _ u o => (propose_atom _ _ ht ht' hA _ u o).1)
    (fun _ u o => (propose_atom _ _ ht ht' hA _ u o).2) b 0 hp
  simpa only [eq_run,eq_prob] using h

#print axioms phase_event_law
end
end Paper01.GapEndUniform
