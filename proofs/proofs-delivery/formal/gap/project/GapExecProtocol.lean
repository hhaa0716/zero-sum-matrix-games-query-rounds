import GapExecDraw
import FrontPrivatePath

/-! One input-independent cached rule executes the independently drawn
multiscale probes, a first-transcript local solver and the empirical cuts.
The same tape can be shared across different parallel thresholds. -/
namespace Paper01.GapExecProtocol
open MeasureTheory Adaptive BinaryReduction.FrontTwoBatch FrontHistLocal FrontHistory
open Upper.IntervalSolver Upper VaryingSeed
noncomputable section
variable {n g d l k : ℕ} [NeZero n]

abbrev Centers (n : ℕ) := ℕ → ℝ → Hist n → Mix (Fin n) × Mix (Fin n)
abbrev Solver (n d l : ℕ) :=
  Probe n d l → (Fin n → Fin n → ℝ) → Mix (Fin n) × Mix (Fin n)
abbrev Record (n d l k : ℕ) := Probe n d l × (Fin k → Fin n) × (Fin k → Fin n)
abbrev Coins := ℕ → GapExecDraw.Seed

instance : Inhabited GapExecDraw.Seed := ⟨(((0,0),(0,0)),(0,0))⟩

private def recParams (k : ℕ) (hk : 0<k) : FrontHistPolicy.Params 1 k :=
  ⟨0,0,0,by decide,hk,le_rfl,le_rfl⟩

def draw (L : Solver n d l) (A : Board n) (z : GapExecDraw.PairSeed)
    (p : Probe n d l) : Emp n k :=
  let xy := L p (surrogate p A)
  GapExecDraw.emp k xy.1 xy.2 z

def pools (C : Centers n) (t : ℕ) (v : ℝ) (h : Hist n) (z : GapExecDraw.FirstSeed) :
    Probe n d l := GapExecDraw.probe d l (C t v h).1 (C t v h).2 z

def sample (C : Centers n) (L : Solver n d l) (A : Board n) (v : ℝ) (t : ℕ) (h : Hist n)
    (z : GapExecDraw.Seed) : Record n d l k :=
  let p := pools C t v h z.1
  let e : Emp n k := draw L A z.2 p
  (p, e.rows, e.cols)

def step (hk : 0<k) (A : Board n) (t : ℕ) (h : Hist n) (r : Record n d l k) : Hist n :=
  FrontHistPolicy.record (recParams k hk) A t h ⟨r.2.1,r.2.2⟩

def history (C : Centers n) (L : Solver n d l) (hk : 0<k) (A : Board n) (v : ℝ)
    (z : Coins) (T : ℕ) := FrontPrivatePath.forward (sample C L A v) (step hk A) (empty n) z T

def policy (C : Centers n) (L : Solver n d l) (hk : 0<k) (vs : Fin g → ℝ) (z : Coins) :
    Policy n g d l k (Fin g → Hist n) ((Fin g → Hist n) × (Fin g → Emp n k)) where
  initial := fun _ => empty n
  probes := fun t h i => pools C t (vs i) (h i) (z t).1
  middle := fun t h A => (h, fun i => draw L A (z t).2 (pools C t (vs i) (h i) (z t).1))
  empirical := fun _ m => m.2
  advance := fun t m A i => FrontHistPolicy.record (recParams k hk) A t (m.1 i) (m.2 i)

theorem state_history (C : Centers n) (L : Solver n d l) (hk : 0<k) (vs : Fin g → ℝ)
    (z : Coins) (A : Board n) (T : ℕ) (i : Fin g) :
    state (policy C L hk vs z) A T i = history C L hk A (vs i) z T := by
  induction T with
  | zero => rfl
  | succ t ih =>
    let old := state (policy C L hk vs z) A t
    let ps : Fin g → Probe n d l := fun j => pools C t (vs j) (old j) (z t).1
    let es : Fin g → Emp n k := fun j => draw L (masked (firstCells ps) A) (z t).2 (ps j)
    change FrontHistPolicy.record (recParams k hk) (masked (secondCells es) A) t (old i) (es i) =
      step hk A t (history C L hk A (vs i) z t) (sample C L A (vs i) t (history C L hk A (vs i) z t) (z t))
    rw [FrontHistPolicy.record_read]
    have clean : es i = draw L A (z t).2 (ps i) := by
      dsimp only [es,draw]
      rw [surrogate_read]
    rw [clean]
    change FrontHistPolicy.record (recParams k hk) A t (old i)
      (draw L A (z t).2 (pools C t (vs i) (old i) (z t).1)) = _
    change old i = history C L hk A (vs i) z t at ih
    rw [ih]
    rfl

theorem history_observed (C : Centers n) (L : Solver n d l) (hk : 0<k) (v : ℝ)
    (z : Coins) (A : Board n) (T : ℕ) : Observed (mat A) (history C L hk A v z T) T := by
  induction T with
  | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
  | succ t ih => exact FrontHistPolicy.observed_record (recParams k hk) t A _ _ ih

/-- The decoder returns the very same adaptive histories used in the
statistical analysis, with true payoffs for both empirical cuts. -/
theorem actual (C : Centers n) (L : Solver n d l) (hk : 0<k) (vs : Fin g → ℝ)
    (z : Coins) (A : Board n) (T : ℕ) :
    let R := policy C L hk vs z
    let tr := Adaptive.run (ask R) (fun _ => A) (2*T)
    tr.length = 2*T ∧ queryCount tr ≤ budget n g d l k T ∧
      ∀ i, decode R T tr i = history C L hk A (vs i) z T ∧
        Observed (mat A) (decode R T tr i) T := by
  obtain ⟨depth,paid,read⟩ := actual_run (policy C L hk vs z) T A
  refine ⟨depth,paid,fun i => ?_⟩
  have same := (congrFun read i).trans (state_history C L hk vs z A T i)
  refine ⟨same, ?_⟩
  rw [same]
  exact history_observed C L hk (vs i) z A T

def weight (C : Centers n) (L : Solver n d l) (A : Board n) (v : ℝ) (t : ℕ) (h : Hist n)
    (r : Record n d l k) : ℝ :=
  let xy := L r.1 (surrogate r.1 A)
  GapExecDraw.probeWeight (C t v h).1 (C t v h).2 r.1 *
    GapExecDraw.empWeight xy.1 xy.2 ⟨r.2.1,r.2.2⟩

theorem atom (C : Centers n) (L : Solver n d l) (A : Board n) (v : ℝ) (t : ℕ) (h : Hist n)
    (r : Record n d l k) : MeasurableSet {z | sample C L A v t h z = r} ∧
      GapExecDraw.law.real {z | sample C L A v t h z = r} = weight C L A v t h r := by
  rcases r with ⟨p,a,b⟩
  let F := fun p => L p (surrogate p A)
  have q := GapExecDraw.both_atom (C t v h).1 (C t v h).2 F p (⟨a,b⟩ : Emp n k)
  have eq : {z | sample C L A v t h z = (p,a,b)} =
      {z | GapExecDraw.both (C t v h).1 (C t v h).2 F z = (p,⟨a,b⟩)} := by
    ext z
    simp only [Set.mem_ofPred_eq,sample,pools, F,draw,GapExecDraw.both,GapExecDraw.emp,
      Prod.mk.injEq, Emp.mk.injEq]
  rw [eq]
  exact q

/-- Exact pushforward law, including events chosen from all recorded payoff
vectors. It imposes no measurable-space assumption on the selected centers. -/
theorem event_law (C : Centers n) (L : Solver n d l) (hk : 0<k) (A : Board n) (v : ℝ)
    (T : ℕ) (good : Hist n → Prop) :
    MeasurableSet {z : Fin T → GapExecDraw.Seed |
        good (history C L hk A v (FrontPrivatePath.tapeAt z) T)} ∧
      (Measure.pi (fun _ : Fin T => GapExecDraw.law)).real
        {z | good (history C L hk A v (FrontPrivatePath.tapeAt z) T)} =
      VaryingTree.probability (weight C L A v) (step hk A) good T 0 (empty n) :=
  FrontPrivatePath.event_law GapExecDraw.law _ _ _ good
    (fun t h r => (atom C L A v t h r).1) (fun t h r => (atom C L A v t h r).2) (empty n) T

#print axioms actual
#print axioms event_law
end
end Paper01.GapExecProtocol
