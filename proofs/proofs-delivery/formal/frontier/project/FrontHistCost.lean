import FrontHistRandom
import FrontCellMeasure

/-! Measurability of the exact paid cost of the cached, shared-tape policy.
Both probe and empirical addresses are retained in the finite observation
at each date, even when the next empirical history discards the probes. -/
namespace Paper01.FrontHistCost
open BinaryReduction.FrontTwoBatch FrontHistPolicy FrontPrivatePath FrontHistory
open FrontHistRandom FrontRoundRandom MeasureTheory
noncomputable section

variable {n g d l k : ℕ} [NeZero n] (P : Params d k)

private def pairAt (l : ℕ) (A : Board n) (v : ℝ) (t : ℕ) (z : Seed) : Probe n d l × Emp n k :=
  atom P l A v t (history P l A z v t) (z t)

private theorem pair_fiber (l : ℕ) (A : Board n) (v : ℝ) (T t : ℕ)
    (a : Probe n d l × Emp n k) :
    MeasurableSet {z : Fin T → Seeds | pairAt P l A v t (tapeAt z) = a} := by
  let f := observation (atom P l A v) (FrontHistRandom.next P A) (empty n) T t
  have m := readout_measurable f (observation_finite ..)
    (observation_fiber (atom P l A v) (FrontHistRandom.next P A) (atom_fiber P l A v) (empty n) T t)
    (fun y => y.2 = a)
  simpa only [f,observation,forward_eq,pairAt] using m

private theorem probes_actual (l : ℕ) (vs : Fin g → ℝ) (A : Board n) (t : ℕ) (z : Seed) :
    (policy P l z vs).probes t (state (policy P l z vs) A t) =
      fun i => (pairAt P l A (vs i) t z).1 := by
  funext i
  change sampleProbe P l _ t (vs i) (state (policy P l z vs) A t i) = _
  rw [state_history]
  rfl

private theorem empirical_actual (l : ℕ) (vs : Fin g → ℝ) (A : Board n) (t : ℕ) (z : Seed) :
    (policy P l z vs).empirical t (mid (policy P l z vs) A t) =
      fun i => (pairAt P l A (vs i) t z).2 := by
  let R := policy (n:=n) P l z vs
  let ps := R.probes t (state R A t)
  funext i
  change sampleEmp P (z t).2 (ps i) (masked (firstCells ps) A) = _
  rw [sampleEmp_read]
  change sampleEmp P _ (sampleProbe P l _ t (vs i) (state (policy P l z vs) A t i)) A = _
  rw [state_history]
  rfl

theorem hit_measurable (l : ℕ) (vs : Fin g → ℝ) (A : Board n) (T u : ℕ) (c : Cell n) :
    MeasurableSet {z : Fin T → Seeds | c ∈ cells (policy P l (tapeAt z) vs) A u} := by
  classical
  let t := u/2
  let f (i : Fin g) (z : Fin T → Seeds) := pairAt P l A (vs i) t (tapeAt z)
  have h (Q : (Fin g → Probe n d l × Emp n k) → Prop) :
      MeasurableSet {z | Q (fun i => f i z)} :=
    joint_measurable (Y := fun _ => Probe n d l × Emp n k) f (fun _ => Set.toFinite _)
      (fun i => pair_fiber P l A (vs i) T t) Q
  by_cases he : u%2=0
  · have hu : u=2*t := by dsimp [t]; omega
    simpa only [hu,cells_even,probes_actual,f] using h (fun a => c ∈ firstCells (fun i => (a i).1))
  · have hu : u=2*t+1 := by dsimp [t]; omega
    simpa only [hu,cells_odd,empirical_actual,f] using
      h (fun a => c ∈ secondCells (fun i => (a i).2))

theorem paid_measurable (l : ℕ) (vs : Fin g → ℝ) (A : Board n) (T : ℕ) :
    Measurable (fun z : Fin T → Seeds =>
      Adaptive.queryCount (Adaptive.run (ask (policy P l (tapeAt z) vs)) (fun _ => A) (2*T))) := by
  simp only [paid_eq]
  exact FrontCellMeasure.card_union (fun u z => cells (policy P l (tapeAt z) vs) A u) (2*T)
    (fun u _ => hit_measurable P l vs A T u)

#print axioms paid_measurable
end
end Paper01.FrontHistCost

