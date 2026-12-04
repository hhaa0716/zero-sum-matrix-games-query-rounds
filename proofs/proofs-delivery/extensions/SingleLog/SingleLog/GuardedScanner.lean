import SingleLog.GuardBallot
import SingleLog.ScannerCrossTest

/-! Each proposed ticket pair is tested inside the current paid rectangle.
A proposal that would exceed the wealth bound is replaced by an ordinary
pair of ballots whose winners make the total nonincreasing. The corrected
wealth is carried into the next microstep and the next rectangle. -/
namespace Paper01.SingleLog.GuardedScanner
open RectangleRun CumulativeScan RoundedTrajectory ScannerSpecialists ScannerRawTape
open scoped Classical
noncomputable section
variable {n T K H M m : ℕ}

def ballot (hH : 2^M ≤ H) (C : Controller (Copy n T) Unit) (η B : ℝ) (i : ℕ)
    (w : Wealth n T) (p : Pair (Copy n T) H M) : Pair (Copy n T) H M :=
  if total (step hH C η i w p) ≤ B then p
  else if safe : ∃ q, total (step hH C η i w q) ≤ total w then safe.choose else p

theorem ballot_safe (hH : 2^M ≤ H) (C : Controller (Copy n T) Unit) (η B : ℝ)
    (i : ℕ) (w : Wealth n T) (p : Pair (Copy n T) H M)
    (hη : 0≤η) (v : valid M w) (budget : total w ≤ B) :
    total (step hH C η i w (ballot hH C η B i w p)) ≤ B := by
  by_cases h : total (step hH C η i w p) ≤ B
  · simpa only [ballot, if_pos h] using h
  · have safe := GuardBallot.exists_safe hH C i w η hη v
    simpa only [ballot, if_neg h, dif_pos safe] using safe.choose_spec.trans budget

def runMicro (hH : 2^M ≤ H) (η B : ℝ) (C : Controller (Copy n T) Unit)
    (start : Wealth n T) (tape : ℕ → Pair (Copy n T) H M) (offset : ℕ) :
    ℕ → Wealth n T
  | 0 => start
  | k+1 =>
    let w := runMicro hH η B C start tape offset k
    step hH C η (offset+k) w (ballot hH C η B (offset+k) w (tape k))

variable (rs cs : Fin m → Fin n) (hm : 0<m) (hT : 1<T) (hH : 2^M ≤ H)
  (η : ℝ) (z : Ballots n T K H M) (B : ℝ)

def trace (s : ScanState n T) (A : Table n) (k : ℕ) : Wealth n T :=
  runMicro hH η B (controller rs cs hm hT s A) s.memory (stageTape z s.time) (s.time*K) k

def effective (s : ScanState n T) (A : Table n) (k : Fin K) : Pair (Copy n T) H M :=
  ballot hH (controller rs cs hm hT s A) η B (s.time*K+k)
    (trace rs cs hm hT hH η z B s A k) (stageTape z s.time k)

def chosen (s : ScanState n T) (A : Table n) (k : Fin K) :=
  pick hH (controller rs cs hm hT s A) (s.time*K+k) (trace rs cs hm hT hH η z B s A k)
    (effective rs cs hm hT hH η z B s A k)

def phase (s : ScanState n T) (A : Table n) : Moves n K (Wealth n T) where
  row := fun k => (chosen rs cs hm hT hH η z B s A k).1.1
  col := fun k => (chosen rs cs hm hT hH η z B s A k).2.1
  memory := trace rs cs hm hT hH η z B s A K

def localScanner : Local n T K m (Wealth n T) Unit :=
  { scanner rs cs hm hT hH η z with select := phase rs cs hm hT hH η z B }

theorem phase_safe (s : ScanState n T) (A : Table n) (hη : 0≤η ∧ η≤1/2)
    (start : valid (s.time*K) s.memory) (initial : total s.memory ≤ B)
    (horizon : s.time*K+K ≤ M) (k : ℕ) (hk : k≤K) :
    valid (s.time*K+k) (trace rs cs hm hT hH η z B s A k) ∧
      total (trace rs cs hm hT hH η z B s A k) ≤ B := by
  induction k with
  | zero => exact ⟨start,initial⟩
  | succ k ih =>
    obtain ⟨previous,low⟩ := ih (by omega)
    have earlier : s.time*K+k ≤ M := by omega
    have wide : valid M (trace rs cs hm hT hH η z B s A k) :=
      ⟨fun i => RawWeightBounds.weaken_range earlier (previous.1 i),
       fun i => RawWeightBounds.weaken_range earlier (previous.2 i)⟩
    let C := controller rs cs hm hT s A
    let w := trace rs cs hm hT hH η z B s A k
    let p := stageTape z s.time k
    exact ⟨step_valid hH C hη (s.time*K+k) w (ballot hH C η B _ w p) previous,
      ballot_safe hH C η B _ w p hη.1 wide low⟩

theorem trace_effective (s : ScanState n T) (A : Table n) (z' : Ballots n T K H M)
    (hs : ∀ k : Fin K, stageTape z' s.time k = effective rs cs hm hT hH η z B s A k)
    (k : ℕ) (hk : k≤K) :
    ScannerSpecialists.trace rs cs hm hT hH η z' s A k = trace rs cs hm hT hH η z B s A k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change step hH _ η _ (ScannerSpecialists.trace rs cs hm hT hH η z' s A k)
      (stageTape z' s.time k) = _
    rw [ih (by omega), hs ⟨k,by omega⟩]
    rfl

theorem phase_effective (s : ScanState n T) (A : Table n) (z' : Ballots n T K H M)
    (hs : ∀ k : Fin K, stageTape z' s.time k = effective rs cs hm hT hH η z B s A k) :
    ScannerSpecialists.phase rs cs hm hT hH η z' s A = phase rs cs hm hT hH η z B s A := by
  have wins (k : Fin K) : ScannerSpecialists.chosen rs cs hm hT hH η z' s A k =
      chosen rs cs hm hT hH η z B s A k := by
    simp only [ScannerSpecialists.chosen, chosen, trace_effective rs cs hm hT hH η z B s A z' hs k k.isLt.le, hs k]
  simp only [ScannerSpecialists.phase, phase, wins,
    trace_effective rs cs hm hT hH η z B s A z' hs K le_rfl]

theorem same_quiet (s : ScanState n T) (A : Table n)
    (h : ¬crossTest rs cs hm hT hH η z B s A) :
    phase rs cs hm hT hH η z B s A = ScannerSpecialists.phase rs cs hm hT hH η z s A := by
  have raw (k : ℕ) (hk : k≤K) : total (ScannerSpecialists.trace rs cs hm hT hH η z s A k) ≤ B :=
    le_of_not_gt (fun p => h ⟨k,hk,p⟩)
  have same (k : ℕ) (hk : k≤K) :
      trace rs cs hm hT hH η z B s A k = ScannerSpecialists.trace rs cs hm hT hH η z s A k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      let C := controller rs cs hm hT s A
      let i := s.time*K+k
      let p := stageTape z s.time k
      let w := ScannerSpecialists.trace rs cs hm hT hH η z s A k
      have pass : total (step hH C η i w p) ≤ B := raw _ hk
      change step hH C η i (trace rs cs hm hT hH η z B s A k)
        (ballot hH C η B i (trace rs cs hm hT hH η z B s A k) p) = _
      rw [ih (by omega)]
      exact congrArg (step hH C η i w) (if_pos pass : ballot hH C η B i w p = p)
  apply (phase_effective rs cs hm hT hH η z B s A z ?_).symm
  intro k
  unfold effective
  rw [same k k.isLt.le]
  exact (if_pos (raw (k+1) k.isLt)).symm

#print axioms phase_safe
#print axioms phase_effective
#print axioms same_quiet
end
end Paper01.SingleLog.GuardedScanner
