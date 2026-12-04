import SingleLog.ScannerQuietBounds
import SingleLog.ScannerRawTape
import SingleLog.GuardedScanner

/-! Effective raw ballots provide a board-dependent witness to the path of the
guarded scanner. The guarded scanner itself uses its original private tape. -/
namespace Paper01.SingleLog.GuardedReplay
open Finset RectangleRun CumulativeScan ScannerSpecialists CumulativeBounds
open ScannerRawTape Parameters SpecialistRates
open scoped Classical
noncomputable section
variable {n T K m : ℕ} {W Y : Type}

private theorem same_rect (G F : Local n T K m W Y) (hr : G.rowSample = F.rowSample)
    (hc : G.colSample = F.colSample) (s : CumulativeScan.State n T W) :
    G.algorithm.rectangle s = F.algorithm.rectangle s := by
  simp only [Algorithm.rectangle, Local.algorithm, hr, hc]

/-- Completing a line scan with the same selected moves retains the same
violations and carries the same wealth. -/
private def scanNext (L : Local n T K m W Y) (A : Table n) (s : CumulativeScan.State n T W)
    (d : Moves n K W) : CumulativeScan.State n T W :=
  L.algorithm.advance s d (Algorithm.mask (L.algorithm.lines d) A)

private theorem next_eq (G F : Local n T K m W Y) (hr : G.rowSample = F.rowSample)
    (hc : G.colSample = F.colSample) (A : Table n) (s : CumulativeScan.State n T W)
    (d : Moves n K W) : scanNext G A s d = scanNext F A s d := by
  simp only [scanNext, Local.algorithm, Local.update, Algorithm.lines, hr, hc]

private theorem stage_succ (L : Local n T K m W Y) (A : Table n) (a : ℕ) :
    L.algorithm.stage A (a+1) = scanNext L A (L.algorithm.stage A a) (L.selections A a) := rfl

/-- Compare phase selectors only on the states and masked rectangles visited
by G. Their returned moves include the wealth carried to the next phase. -/
theorem same_stages (G F : Local n T K m W Y) (A : Table n)
    (hr : G.rowSample = F.rowSample) (hc : G.colSample = F.colSample)
    (hi : G.initial = F.initial)
    (moves : ∀ a<T, let s := G.algorithm.stage A a
      let V := Algorithm.mask (G.algorithm.rectangle s) A
      G.select s V = F.select s V) :
    (∀ a≤T, G.algorithm.stage A a = F.algorithm.stage A a) ∧
      (∀ a<T, G.selections A a = F.selections A a) := by
  have sameAt (a : ℕ) (ha : a<T) (states : G.algorithm.stage A a = F.algorithm.stage A a) :
      G.selections A a = F.selections A a := by
    let s := G.algorithm.stage A a
    calc
      _ = F.select s (Algorithm.mask (G.algorithm.rectangle s) A) := moves a ha
      _ = F.select s (Algorithm.mask (F.algorithm.rectangle s) A) := by rw [same_rect G F hr hc]
      _ = F.selections A a := by
        change F.select (G.algorithm.stage A a) _ = F.select (F.algorithm.stage A a) _
        dsimp only [s]
        rw [states]
  have states (a : ℕ) (ha : a≤T) : G.algorithm.stage A a = F.algorithm.stage A a := by
    induction a with
    | zero => simp only [Algorithm.stage, Local.algorithm, hi]
    | succ a ih =>
      have old := ih (by omega)
      rw [stage_succ, stage_succ, next_eq G F hr hc, sameAt a (by omega) old, old]
  exact ⟨states, fun a ha => sameAt a ha (states a ha.le)⟩

/-- A local test that remains quiet on the compared trace remains quiet
on the raw trace through its last rectangle. -/
theorem transfer_quiet (G F : Local n T K m W Y) (A : Table n)
    (hr : G.rowSample = F.rowSample) (hc : G.colSample = F.colSample) (hT : 0<T)
    (test : CumulativeScan.State n T W → Table n → Prop)
    (states : ∀ a≤T, G.algorithm.stage A a = F.algorithm.stage A a)
    (quiet : ∀ a<T, let s := G.algorithm.stage A a
      ¬ test s (Algorithm.mask (G.algorithm.rectangle s) A)) :
    ¬ F.algorithm.triggered test A (T-1) := by
  rintro ⟨a,ha,h⟩
  have inRange : a<T := by omega
  apply quiet a inRange
  rw [same_rect G F hr hc, states a inRange.le]
  exact h


private theorem transfer_awake {n T : ℕ} {R : ℝ} (kept₁ kept₂ : ℕ → Finset (Fin n))
    (gain₁ gain₂ : ℕ → Fin n → ℚ)
    (kept : ∀ a < T, kept₂ a = kept₁ a)
    (gain : ∀ a < T, gain₂ a = gain₁ a)
    (bound : AwakeBound (T:=T) kept₁ gain₁ R) : AwakeBound (T:=T) kept₂ gain₂ R := by
  intro i q k hk
  refine le_trans (le_of_eq (sum_congr rfl fun a ha => ?_)) (bound i q k hk)
  have haT := (mem_range.mp ha).trans_le hk
  simp only [kept a haT, omitted, gain a haT]

/-- Transfer both awake-copy prefix bounds and legality of each selected pair.
Only states and moves through the stated finite horizon are used. -/
theorem pathBounds_transfer {n T K m : ℕ} {W Y : Type}
    (F G : Local n T K m W Y) (A : Table n) {R : ℝ}
    (rowSample : G.rowSample = F.rowSample) (colSample : G.colSample = F.colSample)
    (stage : ∀ a, a ≤ T → G.algorithm.stage A a = F.algorithm.stage A a)
    (moves : ∀ a, a < T → G.selections A a = F.selections A a)
    (bound : ScanDecoder.PathBounds F A R) : ScanDecoder.PathBounds G A R := by
  have rows (a : ℕ) (ha : a<T) :
      G.algorithm.rows (G.algorithm.stage A a) = F.algorithm.rows (F.algorithm.stage A a) := by
    change support G.rowSample ∪ (G.algorithm.stage A a).rowViol =
      support F.rowSample ∪ (F.algorithm.stage A a).rowViol
    rw [rowSample, stage a ha.le]
  have cols (a : ℕ) (ha : a<T) :
      G.algorithm.cols (G.algorithm.stage A a) = F.algorithm.cols (F.algorithm.stage A a) := by
    change support G.colSample ∪ (G.algorithm.stage A a).colViol =
      support F.colSample ∪ (F.algorithm.stage A a).colViol
    rw [colSample, stage a ha.le]
  constructor
  · exact transfer_awake _ _ _ _ rows (fun a ha => by simp only [rowDelta, moves a ha]) bound.row
  · exact transfer_awake _ _ _ _ cols (fun a ha => by simp only [colDelta, moves a ha]) bound.col
  · intro a z
    simpa only [Algorithm.rectangle, rows a a.isLt, cols a a.isLt, moves a a.isLt]
      using bound.inside a z

variable {M H : ℕ}

/-- Record the effective block on each rectangle visited by the guarded
path. This is a proof witness for a fixed board, independent of future phases. -/
def effective (G : Local n T K m (Wealth n T) Unit)
    (orders : ScanState n T → Table n → Orders n T K H M) (A : Table n) :
    Ballots n T K H M := fun a =>
  let s := G.algorithm.stage A a
  orders s (Algorithm.mask (G.algorithm.rectangle s) A)

private theorem effective_at (G : Local n T K m (Wealth n T) Unit)
    (orders : ScanState n T → Table n → Orders n T K H M) (A : Table n) (a : Fin T) :
    let s := G.algorithm.stage A a
    let V := Algorithm.mask (G.algorithm.rectangle s) A
    stageTape (effective G orders A) s.time =
      stageTape (fun _ : Fin T => orders s V) s.time := by
  dsimp only
  rw [G.stage_time A a]
  exact (tape_at_phase (effective G orders A) a).trans (tape_at_phase _ a).symm

/-- Assemble one raw ballot table that replays all guarded phases, including
their transferred wealth, while its observed crossing test stays false. -/
theorem replay (rs cs : Fin m → Fin n) (hm : 0<m) (hT : 1<T) (hH : 2^M ≤ H)
    (η B : ℝ) (G : Local n T K m (Wealth n T) Unit)
    (orders : ScanState n T → Table n → Orders n T K H M) (A : Table n)
    (hr : G.rowSample = rs) (hc : G.colSample = cs)
    (hi : G.initial = ⟨fun _ => 1, fun _ => 1, ()⟩)
    (picks : ∀ a<T, let s := G.algorithm.stage A a
      let V := Algorithm.mask (G.algorithm.rectangle s) A
      G.select s V = phase rs cs hm hT hH η (fun _ => orders s V) s V)
    (safe : ∀ a<T, let s := G.algorithm.stage A a
      let V := Algorithm.mask (G.algorithm.rectangle s) A
      ¬ crossTest rs cs hm hT hH η (fun _ => orders s V) B s V) :
    let e := effective G orders A
    let F := scanner rs cs hm hT hH η e
    (∀ a≤T, G.algorithm.stage A a = F.algorithm.stage A a) ∧
    (∀ a<T, G.selections A a = F.selections A a) ∧
      ¬ F.algorithm.triggered (crossTest rs cs hm hT hH η e B) A (T-1) := by
  intro e F
  have moves (a : ℕ) (ha : a<T) :
      let s := G.algorithm.stage A a
      let V := Algorithm.mask (G.algorithm.rectangle s) A
      G.select s V = F.select s V := by
    intro s V
    change G.select s V = phase rs cs hm hT hH η e s V
    rw [picks a ha]
    have eqTape := effective_at G orders A ⟨a,ha⟩
    unfold phase chosen trace
    rw [show stageTape e s.time = stageTape (fun _ : Fin T => orders s V) s.time from eqTape]
  obtain ⟨states, selected⟩ := same_stages G F A hr hc hi moves
  refine ⟨states,selected,transfer_quiet G F A hr hc (by omega) _ states ?_⟩
  intro a ha s
  have h := safe a ha
  let V := Algorithm.mask (G.algorithm.rectangle s) A
  change ¬ crossTest rs cs hm hT hH η (fun _ => orders s V) B s V at h
  change ¬ crossTest rs cs hm hT hH η e B s V
  have eqTape := effective_at G orders A ⟨a,ha⟩
  unfold crossTest trace at h ⊢
  rw [show stageTape e s.time = stageTape (fun _ : Fin T => orders s V) s.time from eqTape]
  exact h

/-- The initial wealth of the two copies of each action and omitted stage
already fits the manuscript's threshold. -/
theorem initial_bound (n T : ℕ) (hn : 0<n) :
    RoundedTrajectory.total (⟨fun _ => 1, fun _ => 1, ()⟩ : Wealth n T) ≤ threshold n T := by
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have scale : (1:ℝ) ≤ (2 * (n:ℝ))^3 := one_le_pow₀ (by linarith)
  have pos : 0 ≤ (n:ℝ) * T := by positivity
  have mult := mul_le_mul_of_nonneg_left scale (show 0 ≤ 32 * (n:ℝ) * T by positivity)
  simp [RoundedTrajectory.total, threshold, Copy] at *
  linarith only [pos,mult]

/-- Propagate the microstep invariant across genuine phase boundaries.
The memory after draining the chosen lines is the last microstep's memory. -/
private theorem all_prefixes (G : Local n T K m (Wealth n T) Unit)
    (run : ScanState n T → Table n → ℕ → Wealth n T) (A : Table n) (B : ℝ)
    (hM : T*K ≤ M) (start : RoundedTrajectory.valid 0 G.initial ∧
      RoundedTrajectory.total G.initial ≤ B)
    (last : ∀ u D, (G.select u D).memory = run u D K)
    (safe : ∀ u D, u.time*K+K ≤ M →
      RoundedTrajectory.valid (u.time*K) u.memory → RoundedTrajectory.total u.memory ≤ B →
      ∀ k ≤ K, RoundedTrajectory.valid (u.time*K+k) (run u D k) ∧
        RoundedTrajectory.total (run u D k) ≤ B) :
    ∀ a<T, let u := G.algorithm.stage A a
      let D := Algorithm.mask (G.algorithm.rectangle u) A
      ∀ k ≤ K, RoundedTrajectory.total (run u D k) ≤ B := by
  let st := G.algorithm.stage A
  let obs (a : ℕ) := Algorithm.mask (G.algorithm.rectangle (st a)) A
  have each (a : ℕ) (ha : a<T) (hs : RoundedTrajectory.valid (a*K) (st a).memory ∧
      RoundedTrajectory.total (st a).memory ≤ B) (k : ℕ) (hk : k≤K) :
      RoundedTrajectory.valid (a*K+k) (run (st a) (obs a) k) ∧
      RoundedTrajectory.total (run (st a) (obs a) k) ≤ B := by
    have ht : (st a).time = a := G.stage_time A a
    have room : a*K+K ≤ M := by
      rw [← Nat.succ_mul]
      exact (Nat.mul_le_mul_right K ha).trans hM
    have h := safe (st a) (obs a)
    rw [ht] at h
    exact h room hs.1 hs.2 k hk
  have entry (a : ℕ) (ha : a≤T) : RoundedTrajectory.valid (a*K) (st a).memory ∧
      RoundedTrajectory.total (st a).memory ≤ B := by
    induction a with
    | zero =>
      change RoundedTrajectory.valid (0*K) G.initial ∧ RoundedTrajectory.total G.initial ≤ B
      simpa only [Nat.zero_mul] using start
    | succ a ih =>
      have h := each a (by omega) (ih (by omega)) K le_rfl
      have endMem : (st (a+1)).memory = run (st a) (obs a) K :=
        last (st a) (obs a)
      simpa only [Nat.succ_mul,endMem] using h
  intro a ha _ _ k hk
  exact (each a ha (entry a ha.le) k hk).2

/-- On every board and every original ballot table, all phases of the
guarded scanner, including the last one, have one jointly quiet raw replay. -/
theorem guarded_replay (rs cs : Fin m → Fin n) (hm : 0<m) (hT : 1<T)
    (hH : 2^M≤H) (η B : ℝ) (hη : 0≤η ∧ η≤1/2) (hM : T*K≤M)
    (start : RoundedTrajectory.total (⟨fun _ => 1,fun _ => 1,()⟩ : Wealth n T) ≤ B)
    (z : Ballots n T K H M) (A : Table n) :
    let G := GuardedScanner.localScanner rs cs hm hT hH η z B
    let orders := GuardedScanner.effective rs cs hm hT hH η z B
    let e := effective G orders A
    let F := scanner rs cs hm hT hH η e
    (∀ a≤T, G.algorithm.stage A a = F.algorithm.stage A a) ∧
    (∀ a<T, G.selections A a = F.selections A a) ∧
      ¬ F.algorithm.triggered (crossTest rs cs hm hT hH η e B) A (T-1) := by
  intro G orders e F
  let gr := GuardedScanner.trace rs cs hm hT hH η z B
  have init : RoundedTrajectory.valid 0 G.initial := by
    change RoundedTrajectory.valid 0 (⟨fun _ => 1,fun _ => 1,()⟩ : Wealth n T)
    simp [RoundedTrajectory.valid, RoundedTrajectory.inRange]
  have bound := all_prefixes G gr A B hM ⟨init,start⟩ (fun _ _ => rfl)
    (fun u D room good small => GuardedScanner.phase_safe rs cs hm hT hH η z B u D hη
      good small room)
  have phaseTape (u : ScanState n T) (D : Table n) (hu : u.time<T) (k : Fin K) :
      stageTape (fun _ : Fin T => orders u D) u.time k = orders u D k := by
    simp only [stageTape, hu, k.isLt, ↓reduceDIte]
  apply replay rs cs hm hT hH η B G orders A rfl rfl rfl
  · intro a ha u D
    have validTime : u.time<T := (G.stage_time A a).trans_lt ha
    exact (GuardedScanner.phase_effective rs cs hm hT hH η z B u D _ (phaseTape u D validTime)).symm
  · intro a ha u D
    have validTime : u.time<T := (G.stage_time A a).trans_lt ha
    rintro ⟨k,hk,hbad⟩
    rw [GuardedScanner.trace_effective rs cs hm hT hH η z B u D _ (phaseTape u D validTime) k hk] at hbad
    exact (not_lt_of_ge (bound a ha k hk)) hbad

private theorem transfer_certificate (G F : Local n T K m W Y) (A : Table n)
    (hr : G.rowSample = F.rowSample) (hc : G.colSample = F.colSample)
    (Q : Prop) (P : ℝ → Prop)
    (path : (∀ a≤T, G.algorithm.stage A a = F.algorithm.stage A a) ∧
      (∀ a<T, G.selections A a = F.selections A a) ∧ Q)
    (raw : Q → ∃ R, 0≤R ∧ ScanDecoder.PathBounds F A R ∧ P R) :
    ∃ R, 0≤R ∧ ScanDecoder.PathBounds G A R ∧ P R := by
  obtain ⟨R,nonneg,bound,p⟩ := raw path.2.2
  exact ⟨R,nonneg,pathBounds_transfer F G A hr hc path.1 path.2.1 bound,p⟩


/-- Replaying the same table preserves the raw certificate for the concrete
guarded scanner, with no restriction on the proposed tape. -/
theorem certificate_from_raw (rs cs : Fin m → Fin n) (hm : 0<m) (hT : 1<T)
    (hH : 2^M≤H) (η B : ℝ) (hη : 0≤η ∧ η≤1/2) (hM : T*K≤M)
    (start : RoundedTrajectory.total (⟨fun _ => 1,fun _ => 1,()⟩ : Wealth n T) ≤ B)
    (z : Ballots n T K H M) (A : Table n) (P : ℝ → Prop)
    (raw : ∀ e : Ballots n T K H M,
      ¬ (scanner rs cs hm hT hH η e).algorithm.triggered (crossTest rs cs hm hT hH η e B) A (T-1) →
      ∃ R, 0≤R ∧ ScanDecoder.PathBounds (scanner rs cs hm hT hH η e) A R ∧ P R) :
    ∃ R, 0≤R ∧ ScanDecoder.PathBounds (GuardedScanner.localScanner rs cs hm hT hH η z B) A R ∧ P R := by
  let G := GuardedScanner.localScanner rs cs hm hT hH η z B
  let e := effective G (GuardedScanner.effective rs cs hm hT hH η z B) A
  let F := scanner rs cs hm hT hH η e
  exact transfer_certificate G F A (Eq.refl rs) (Eq.refl cs) _ P
    (guarded_replay rs cs hm hT hH η B hη hM start z A) (raw e)


/-- The original guarded scanner and original private tape meet the
joint path certificate without any assumption on the overflow event. -/
theorem certificate (rs cs : Fin m → Fin n) (hn : 0<n) (hm : 0<m) (hT : 1<T)
    (hH : 2^M≤H) (s : ℝ) (hδ : 0<excess s T) (hδ₂ : excess s T≤2)
    (hM : T*samples n T (excess s T) ≤ M)
    (z : Ballots n T (samples n T (excess s T)) H M) (A : Table n)
    (hA : ∀ c, 0≤A c ∧ A c≤1) :
    let G := GuardedScanner.localScanner rs cs hm hT hH (rate T (excess s T)) z (threshold n T)
    ∃ R, 0≤R ∧ ScanDecoder.PathBounds G A R ∧ 1+4*R≤s*((T:ℝ)-1) := by
  have rateb := rate_bounds hT hδ hδ₂
  exact certificate_from_raw rs cs hm hT hH _ _ ⟨rateb.1.le,rateb.2⟩ hM
    (initial_bound n T hn) z A (fun R => 1+4*R≤s*((T:ℝ)-1))
    (fun e => ScannerQuietBounds.certificate rs cs hn hm hT hH s hδ hδ₂ e A hA)

#print axioms guarded_replay
#print axioms certificate
#print axioms initial_bound
#print axioms replay
end
end Paper01.SingleLog.GuardedReplay



