import GapEndPublic
import GapEndPhaseMany
import GapEndPhaseConfidence
import GapEndUniformMany

/-! End-to-end probability on an input-independent tape. The public
bounds are simultaneous: the phase and query limits apply on all tapes,
whereas success is required with high probability for each fixed table. -/
namespace Paper01.GapEndLaw
open GapEnd GapEndRates GapEndPublic GapEndRead GapEndUniform
open Upper.IntervalSolver Upper.ZeroError MeasureTheory
open scoped Classical
noncomputable section
variable {n : ℕ} [NeZero n]

abbrev Tape (n : ℕ) (d : ℝ) :=
  Fin (phases (Real.log n) d) → Fin (pool (Real.log n)) → Raw

def law (n : ℕ) (d : ℝ) : Measure (Tape n d) :=
  Measure.pi (fun _ => Measure.pi (fun _ => rawLaw))

def hist (A : Board n) (d : ℝ) (z : Tape n d) : Hist n :=
  manyDraw A (t d) (steps (Real.log n) d) (block (Real.log n)) (pool (Real.log n))
    (phases (Real.log n) d) [] z

def good (A : Board n) (d : ℝ) (h : Hist n) : Prop :=
  steps (Real.log n) d ≤ h.length ∧ phi A (t d) h ≤ 12*(n:ℝ)^2

theorem single (A : Board n) {d : ℝ} (hx : 200000 ≤ Real.log n)
    (hy : 1 ≤ Real.log (Real.log n)) (hd : 1 ≤ d) (hd' : d ≤ Real.sqrt (Real.log (Real.log n)))
    (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (hv : gameValue (trans A) ≤ d/Real.log n) :
    MeasurableSet {z : Tape n d | good A d (hist A d z)} ∧
    5/6 ≤ (law n d).real {z : Tape n d | good A d (hist A d z)} ∧
    ∀ z : Tape n d, good A d (hist A d z) →
      ∃ pos : 0 < (hist A d z).length,
        (state A (hist A d z) pos).hi-(state A (hist A d z) pos).lo ≤ 1/Real.log n := by
  let x := Real.log n
  let T := steps x d
  let m := block x
  let B := pool x
  let H := phases x d
  have xo : 1 ≤ Real.log n := by linarith
  obtain ⟨hm,hF,_,hpool,hcap,htail,_,_⟩ := finite x d hx hy hd hd'
  have ht := step_range hd
  have posA := fun i j => (hA i j).1
  have stalled := GapEndPhaseMany.unfinished A ht.1 ht.2 posA T m B H hm hF hpool
    (prefix_drift A xo hd hv) hcap
  have clean := GapEndPhaseConfidence.confidence A ht.1 ht.2 hA T m B H (stalled.trans htail)
  have u := many_event_law A (t d) ht.1 ht.2 posA T m B H [] (good A d)
  refine ⟨u.1,?_,?_⟩
  · change 5/6 ≤ (Measure.pi (fun _ : Fin H => Measure.pi (fun _ : Fin B => rawLaw))).real
      {z | good A d (manyDraw A (t d) T m B H [] z)}
    rw [u.2]
    have eqv : (fun h : Hist n => if good A d h then (1:ℝ) else 0) =
        (fun h => if T ≤ h.length ∧ phi A (t d) h ≤ 12*(n:ℝ)^2 then 1 else 0) := by
      funext h
      by_cases hg : good A d h
      · have he : T ≤ h.length ∧ phi A (t d) h ≤ 12*(n:ℝ)^2 := hg
        exact (if_pos hg).trans (if_pos he).symm
      · have he : ¬(T ≤ h.length ∧ phi A (t d) h ≤ 12*(n:ℝ)^2) := hg
        exact (if_neg hg).trans (if_neg he).symm
    rw [eqv]
    norm_num at clean ⊢
    exact clean
  · intro z gz
    exact final_width A xo hd hv (hist A d z) gz.1 gz.2

#print axioms single
end
end Paper01.GapEndLaw
