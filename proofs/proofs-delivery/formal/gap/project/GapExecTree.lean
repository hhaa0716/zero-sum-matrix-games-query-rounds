import GapExecProtocol
import GapNoiseJoint
import FrontHistInvariant

/-! Transfer arbitrary events of the complete two-batch record, including
intermediate pools, to the private tape of the paid protocol. The histogram
of cuts alone need not retain the first-stage samples. -/
namespace Paper01.GapExecTree
open MeasureTheory Finset GapExecProtocol FrontHistory FrontHistLocal
open BinaryReduction.FrontTwoBatch Upper Upper.IntervalSolver
open scoped Classical
noncomputable section
variable {n d l k : ℕ} [NeZero n]

def restore (hk : 0<k) (A : Board n) : List (Record n d l k) → Hist n
  | [] => empty n
  | a::r => step hk A r.length (restore hk A r) a

theorem restore_prefix (hk : 0<k) (A : Board n) (past future : List (Record n d l k)) :
    Prefix past.length (restore hk A past) (restore hk A (future++past)) := by
  induction future with
  | nil => exact fun _ _ => ⟨rfl,rfl,rfl,rfl⟩
  | cons a future ih =>
    apply prefix_trans ih
    apply prefix_restrict (show past.length ≤ (future++past).length by simp)
    exact put_prefix _ _ _ _ _ _

theorem restore_edge (hk : 0<k) (A : Board n) (past future : List (Record n d l k))
    (a : Record n d l k) :
    let h := restore hk A (future ++ a::past)
    h.xs past.length = Upper.ZeroError.empiricalMix hk a.2.1 ∧
    h.ys past.length = Upper.ZeroError.empiricalMix hk a.2.2 ∧
    h.rowPay past.length = rowScores ⟨a.2.1,a.2.2⟩ A ∧
    h.colPay past.length = colScores ⟨a.2.1,a.2.2⟩ A := by
  obtain ⟨hx,hy,hr,hc⟩ :=
    restore_prefix hk A (a::past) future past.length (by simp)
  dsimp only
  rw [← hx,← hy,← hr,← hc]
  exact put_here ..

def push (_t : ℕ) (r : List (Record n d l k)) (a : Record n d l k) := a::r

def choice (C : Centers n) (L : Solver n d l) (hk : 0<k) (A : Board n) (v : ℝ)
    (_t : ℕ) (r : List (Record n d l k)) : GapExecDraw.Seed → Record n d l k :=
  sample C L A v r.length (restore hk A r)

def path (C : Centers n) (L : Solver n d l) (hk : 0<k) (A : Board n) (v : ℝ)
    (z : Coins) := FrontPrivatePath.forward (choice C L hk A v) push [] z

theorem path_length (C : Centers n) (L : Solver n d l) (hk : 0<k) (A : Board n) (v : ℝ)
    (z : Coins) (T : ℕ) : (path C L hk A v z T).length = T := by
  induction T with
  | zero => rfl
  | succ t ih => exact congrArg Nat.succ ih

theorem restore_path (C : Centers n) (L : Solver n d l) (hk : 0<k) (A : Board n) (v : ℝ)
    (z : Coins) (T : ℕ) : restore hk A (path C L hk A v z T) = history C L hk A v z T := by
  induction T with
  | zero => rfl
  | succ t ih =>
    let r := path C L hk A v z t
    change step hk A r.length (restore hk A r)
      (sample C L A v r.length (restore hk A r) (z t)) =
      step hk A t (history C L hk A v z t) (sample C L A v t (history C L hk A v z t) (z t))
    have len : r.length=t := path_length .. 
    change restore hk A r = _ at ih
    rw [len,ih]

private theorem probe_total (x y : Mix (Fin n)) :
    ∑ p : Probe n d l, GapExecDraw.probeWeight x y p = 1 := by
  let U (p : Probe n d l) := {z | GapExecDraw.probe d l x y z = p}
  have dis : Pairwise fun i j => Disjoint (U i) (U j) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ a b => hij (a.symm.trans b)
  have cover : (⋃ p, U p) = Set.univ := by ext u; simp [U]
  calc
    _ = ∑ p, GapExecDraw.firstLaw.real (U p) := sum_congr rfl fun p _ =>
      (GapExecDraw.probe_atom x y p).2.symm
    _ = 1 := by rw [← measureReal_iUnion_fintype dis (fun p => (GapExecDraw.probe_atom x y p).1),
                     cover,probReal_univ]

def laws (C : Centers n) (L : Solver n d l) (hk : 0<k) (A : Board n) (v : ℝ)
    (r : List (Record n d l k)) : GapNoiseJoint.Law (Probe n d l) (Fin n) (Fin n) where
  first := fun p => GapExecDraw.probeWeight (C r.length v (restore hk A r)).1
    (C r.length v (restore hk A r)).2 p
  rows := fun p => (L p (surrogate p A)).1.val
  cols := fun p => (L p (surrogate p A)).2.val
  first_nonneg := fun p => by
    rw [← (GapExecDraw.probe_atom _ _ p).2]
    exact ENNReal.toReal_nonneg
  first_total := probe_total _ _
  row_nonneg := fun p => (L p (surrogate p A)).1.property.1
  row_total := fun p => (L p (surrogate p A)).1.property.2
  col_nonneg := fun p => (L p (surrogate p A)).2.property.1
  col_total := fun p => (L p (surrogate p A)).2.property.2

theorem weight_eq (C : Centers n) (L : Solver n d l) (hk : 0<k) (A : Board n) (v : ℝ)
    (r : List (Record n d l k)) (a : Record n d l k) :
    weight C L A v r.length (restore hk A r) a = GapNoiseJoint.weight (laws C L hk A v r) a := by
  simp only [weight,GapNoiseJoint.weight,laws,GapExecDraw.empWeight,SamplingHit.drawWeight,mul_assoc]

private theorem tree_eq {Y : Type*} [Fintype Y] (P : GapNoiseTree.Kernel Y)
    (good : List Y → Prop) (T t : ℕ) (r : List Y) :
    VaryingTree.probability (fun _ r a => P.w r a) (fun _ r a => a::r) good T t r =
      GapNoiseTree.mean P (fun r => if good r then 1 else 0) T r := by
  induction T generalizing t r with
  | zero => rfl
  | succ t ih => simp only [VaryingTree.probability,GapNoiseTree.mean,ih]

theorem event_law (C : Centers n) (L : Solver n d l) (hk : 0<k) (A : Board n) (v : ℝ)
    (T : ℕ) (good : List (Record n d l k) → Prop) :
    MeasurableSet {z : Fin T → GapExecDraw.Seed | good (path C L hk A v (FrontPrivatePath.tapeAt z) T)} ∧
      (Measure.pi (fun _ : Fin T => GapExecDraw.law)).real
        {z | good (path C L hk A v (FrontPrivatePath.tapeAt z) T)} =
      GapNoiseTree.mean (GapNoiseJoint.kernel k (laws C L hk A v)) (fun r => if good r then 1 else 0) T [] := by
  let P := GapNoiseJoint.kernel k (laws C L hk A v)
  have law := FrontPrivatePath.event_law GapExecDraw.law (fun _ r a => P.w r a)
    (choice C L hk A v) push good
    (fun _ r a => (GapExecProtocol.atom C L A v r.length (restore hk A r) a).1)
    (fun _ r a => (GapExecProtocol.atom C L A v r.length (restore hk A r) a).2.trans
      (weight_eq C L hk A v r a)) [] T
  exact ⟨law.1,law.2.trans (tree_eq P good T 0 [])⟩

#print axioms restore_path
#print axioms event_law
end
end Paper01.GapExecTree
