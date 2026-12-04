import FrontHistLocal
import FrontHistory
import FrontCenterSampling
import FrontProbeRandom

/-! The actual private-tape query policy for parallel threshold trials. The
first paid batch fixes each local saddle; the independently seeded empirical
strategies use the second batch for the exact history update. -/
namespace Paper01.FrontHistPolicy
open BinaryReduction.FrontTwoBatch FrontHistory FrontHistLocal Upper.IntervalSolver Upper.ZeroError
noncomputable section

structure Params (d k : ℕ) where
  e : ℝ
  bs : ℝ
  bl : ℝ
  hsmall : 0<d
  hemp : 0<k
  hs : 0≤bs
  hl : 0≤bl

abbrev Seed := ℕ → unitInterval × unitInterval

variable {n g d l k : ℕ} [NeZero n] (P : Params d k)

def sampleProbe (l : ℕ) (z : unitInterval) (t : ℕ) (v : ℝ) (h : Hist n) : Probe n d l :=
  FrontProbeRandom.probe d l (FrontCenterSampling.smoothMix (Xcenter h t (v+P.e)))
    (FrontCenterSampling.smoothMix (Ycenter h t (v-P.e))) z

def sampleEmp (z : unitInterval) (p : Probe n d l) (A : Board n) : Emp n k :=
  let xy := strategies p (surrogate p A) P.bs P.bl P.hsmall P.hs P.hl
  FrontProbeRandom.emp k xy.1 xy.2 z

def record (A : Board n) (t : ℕ) (h : Hist n) (e : Emp n k) : Hist n :=
  put h t (empiricalMix P.hemp e.rows) (empiricalMix P.hemp e.cols)
    (rowScores e A) (colScores e A)

def round (l : ℕ) (A : Board n) (z : unitInterval × unitInterval) (v : ℝ)
    (t : ℕ) (h : Hist n) : Hist n :=
  record P A t h (sampleEmp P z.2 (sampleProbe P l z.1 t v h) A)

def history (l : ℕ) (A : Board n) (z : Seed) (v : ℝ) : ℕ → Hist n
  | 0 => empty n
  | t+1 => round P l A (z t) v t (history l A z v t)

/-- The policy closes over the tape, thresholds, dimensions and tolerances,
and cannot access the unknown input board until a query is answered. -/
def policy (l : ℕ) (z : Seed) (v : Fin g → ℝ) :
    Policy n g d l k (Fin g → Hist n) ((Fin g → Hist n) × (Fin g → Emp n k)) where
  initial := fun _ => empty n
  probes := fun t h i => sampleProbe P l (z t).1 t (v i) (h i)
  middle := fun t h A => (h, fun i =>
    sampleEmp P (z t).2 (sampleProbe P l (z t).1 t (v i) (h i)) A)
  empirical := fun _ m => m.2
  advance := fun t m A i => record P A t (m.1 i) (m.2 i)

theorem sampleEmp_read (z : unitInterval) (ps : Fin g → Probe n d l) (i : Fin g) (A : Board n) :
    sampleEmp P z (ps i) (masked (firstCells ps) A) = sampleEmp P z (ps i) A := by
  unfold sampleEmp
  rw [surrogate_read]

omit [NeZero n] in
theorem record_read (t : ℕ) (h : Hist n) (es : Fin g → Emp n k) (i : Fin g) (A : Board n) :
    record P (masked (secondCells es) A) t h (es i) = record P A t h (es i) := by
  unfold record
  rw [rowScores_read, colScores_read]

theorem advance_eq (l : ℕ) (z : Seed) (vs : Fin g → ℝ) (A : Board n) (t : ℕ)
    (h : Fin g → Hist n) (i : Fin g) :
    advanceState (policy P l z vs) A t h i = round P l A (z t) (vs i) t (h i) := by
  let ps := fun j => sampleProbe P l (z t).1 t (vs j) (h j)
  let es := fun j => sampleEmp P (z t).2 (ps j) (masked (firstCells ps) A)
  change record P (masked (secondCells es) A) t (h i) (es i) =
    record P A t (h i) (sampleEmp P (z t).2 (ps i) A)
  rw [record_read]
  exact congrArg (record P A t (h i)) (sampleEmp_read P (z t).2 ps i A)

theorem state_history (l : ℕ) (z : Seed) (vs : Fin g → ℝ) (A : Board n) (T : ℕ) (i : Fin g) :
    state (policy P l z vs) A T i = history P l A z (vs i) T := by
  induction T with
  | zero => rfl
  | succ t ih =>
    change advanceState (policy P l z vs) A t (state (policy P l z vs) A t) i =
      round P l A (z t) (vs i) t (history P l A z (vs i) t)
    rw [advance_eq, ih]

omit [NeZero n] in
theorem observed_record (t : ℕ) (A : Board n) (h : Hist n) (e : Emp n k)
    (H : Observed (mat A) h t) : Observed (mat A) (record P A t h e) (t+1) := by
  intro j hj
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with prev | rfl
  · simpa [record, put, Function.update_of_ne prev.ne] using H j prev
  · simpa [record, put] using And.intro (rowScores_exact P.hemp e A) (colScores_exact P.hemp e A)

theorem history_observed (l : ℕ) (z : Seed) (v : ℝ) (A : Board n) (T : ℕ) :
    Observed (mat A) (history P l A z v T) T := by
  induction T with
  | zero => exact fun j h => absurd h (Nat.not_lt_zero j)
  | succ _ ih => exact observed_record P _ _ _ _ ih

theorem concrete_run (l : ℕ) (vs : Fin g → ℝ) (z : Seed) (T : ℕ) (A : Board n) :
    let R := policy P l z vs
    let tr := Paper01.Adaptive.run (ask R) (fun _ => A) (2*T)
    tr.length = 2*T ∧ Paper01.Adaptive.queryCount tr ≤ budget n g d l k T ∧
      ∀ i, decode R T tr i = history P l A z (vs i) T := by
  obtain ⟨depth, cost, value⟩ := actual_run (policy P l z vs) T A
  exact ⟨depth, cost, fun i => (congrFun value i).trans (state_history P l z vs A T i)⟩

#print axioms history_observed
#print axioms concrete_run
end
end Paper01.FrontHistPolicy
