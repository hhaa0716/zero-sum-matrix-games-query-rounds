import GapExecProtocol
import FrontCellMeasure

/-! Measurability of the paid cell count for the common tape of the
multiscale threshold trials. Pools discarded from the history still
appear in the private one-step record. -/
namespace Paper01.GapTierMeas
open MeasureTheory BinaryReduction.FrontTwoBatch FrontPrivatePath FrontHistory FrontHistLocal GapExecProtocol
noncomputable section
variable {n g d l k : ℕ} [NeZero n]

private def atStep (C : Centers n) (L : Solver n d l) (hk : 0<k)
    (A : Board n) (v : ℝ) (t : ℕ) (z : Coins) : Record n d l k :=
  sample C L A v t (history C L hk A v z t) (z t)

private theorem fiber (C : Centers n) (L : Solver n d l) (hk : 0<k)
    (A : Board n) (v : ℝ) (T t : ℕ) (r : Record n d l k) :
    MeasurableSet {z : Fin T → GapExecDraw.Seed | atStep C L hk A v t (tapeAt z) = r} := by
  let samp := sample (k:=k) C L A v
  let next := step (d:=d) (l:=l) hk A
  let f := observation samp next (empty n) T t
  exact readout_measurable f (observation_finite ..)
    (observation_fiber samp next (fun j h p => (atom C L A v j h p).1) (empty n) T t)
    (fun y => y.2 = r)

private theorem probes_actual (C : Centers n) (L : Solver n d l) (hk : 0<k)
    (vs : Fin g → ℝ) (A : Board n) (t : ℕ) (z : Coins) :
    (policy C L hk vs z).probes t (state (policy C L hk vs z) A t) =
      fun i => (atStep C L hk A (vs i) t z).1 := by
  funext i
  change pools C t (vs i) (state (policy C L hk vs z) A t i) (z t).1 = _
  rw [state_history]
  rfl

private theorem empirical_actual (C : Centers n) (L : Solver n d l) (hk : 0<k)
    (vs : Fin g → ℝ) (A : Board n) (t : ℕ) (z : Coins) :
    (policy C L hk vs z).empirical t (mid (policy C L hk vs z) A t) =
      fun i => let r := atStep C L hk A (vs i) t z; ⟨r.2.1,r.2.2⟩ := by
  let R := policy C L hk vs z
  let ps := R.probes t (state R A t)
  funext i
  change draw L (masked (firstCells ps) A) (z t).2 (ps i) = _
  have clean : (draw L (masked (firstCells ps) A) (z t).2 (ps i) : Emp n k) =
      draw L A (z t).2 (ps i) := by
    simp only [draw, surrogate_read]
  rw [clean]
  change draw L A (z t).2 (pools C t (vs i) (state (policy C L hk vs z) A t i) (z t).1) = _
  rw [state_history]
  rfl

theorem hit_measurable (C : Centers n) (L : Solver n d l) (hk : 0<k) (vs : Fin g → ℝ)
    (A : Board n) (T u : ℕ) (c : Cell n) :
    MeasurableSet {z : Fin T → GapExecDraw.Seed | c ∈ cells (policy C L hk vs (tapeAt z)) A u} := by
  classical
  let t := u/2
  let f (i : Fin g) (z : Fin T → GapExecDraw.Seed) := atStep C L hk A (vs i) t (tapeAt z)
  have h (Q : (Fin g → Record n d l k) → Prop) : MeasurableSet {z | Q (fun i => f i z)} :=
    joint_measurable (Y:=fun _ => Record n d l k) f (fun _ => Set.toFinite _)
      (fun i => fiber C L hk A (vs i) T t) Q
  by_cases he : u%2=0
  · have hu : u=2*t := by dsimp [t]; omega
    simpa only [hu,cells_even,probes_actual,f] using h (fun a => c ∈ firstCells (fun i => (a i).1))
  · have hu : u=2*t+1 := by dsimp [t]; omega
    simpa only [hu,cells_odd,empirical_actual,f] using
      h (fun a => c ∈ secondCells (fun i => (⟨(a i).2.1,(a i).2.2⟩ : Emp n k)))

theorem paid_measurable (C : Centers n) (L : Solver n d l) (hk : 0<k) (vs : Fin g → ℝ)
    (A : Board n) (T : ℕ) : Measurable (fun z : Fin T → GapExecDraw.Seed =>
      Adaptive.queryCount (Adaptive.run (ask (policy C L hk vs (tapeAt z))) (fun _ => A) (2*T))) := by
  simp only [paid_eq]
  exact FrontCellMeasure.card_union (fun u z => cells (policy C L hk vs (tapeAt z)) A u) (2*T)
    (fun u _ => hit_measurable C L hk vs A T u)

#print axioms paid_measurable
end
end Paper01.GapTierMeas
