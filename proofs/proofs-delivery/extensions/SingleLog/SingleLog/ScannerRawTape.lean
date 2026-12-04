import SingleLog.ScannerCrossTest
import SingleLog.BlockStage

/-! The same private orders generate both the local rectangle selections
and the random process used to bound their probability of overflow. -/
namespace Paper01.SingleLog.ScannerRawTape
open ScannerSpecialists RectangleRun CumulativeScan RoundedTrajectory PrivateTape
open scoped Classical
noncomputable section

variable {n T K m H M : ℕ}
abbrev Orders (n T K H M : ℕ) := Fin K → Pair (Copy n T) H M

def rectangle (rs cs : Fin m → Fin n) (s : ScanState n T) : Finset (Cell n) :=
  retained rs s.rowViol ×ˢ retained cs s.colViol

def blockController (rs cs : Fin m → Fin n) (hm : 0<m) (hT : 1<T) (A : Table n)
    (_ : ℕ) (s : ScanState n T) :=
  controller rs cs hm hT s (Algorithm.mask (rectangle rs cs s) A)

def extendOrders (u : Orders n T K H M) (j : ℕ) : Pair (Copy n T) H M :=
  if h : j < K then u ⟨j,h⟩ else (1,1)

theorem tape_at_phase (z : Ballots n T K H M) (a : Fin T) :
    stageTape z a = extendOrders (z a) := by
  funext k
  simp only [stageTape, a.isLt, ↓reduceDIte, extendOrders]

private theorem phase_congr (rs cs : Fin m → Fin n) (hm : 0<m) (hT : 1<T) (hH : 2^M ≤ H)
    (η : ℝ) (z z' : Ballots n T K H M) (s : ScanState n T) (A : Table n)
    (h : stageTape z s.time = stageTape z' s.time) :
    phase rs cs hm hT hH η z s A = phase rs cs hm hT hH η z' s A := by
  unfold phase chosen trace
  rw [h]

private def carry (rs cs : Fin m → Fin n) (s : ScanState n T) (A : Table n)
    (d : Moves n K (Wealth n T)) : ScanState n T :=
  let lines := (support d.row ×ˢ Finset.univ) ∪ (Finset.univ ×ˢ support d.col)
  let paid := Algorithm.mask lines A
  let r := addGain s.time s.rowScore (rowGain d paid)
  let c := addGain s.time s.colScore (colGain d paid)
  ⟨s.time+1, s.rowViol ∪ strictViol (support rs) r,
    s.colViol ∪ strictViol (support cs) c, r, c, d.memory⟩

/-- Only the orders of the current phase are supplied to this transition.
Its scores, retained sets and wealth are computed by the physical scanner. -/
def blockNext (rs cs : Fin m → Fin n) (hm : 0<m) (hT : 1<T) (hH : 2^M ≤ H)
    (η : ℝ) (A : Table n) (_ : ℕ) (s : ScanState n T) (u : Orders n T K H M) :
    ScanState n T :=
  carry rs cs s A (phase rs cs hm hT hH η (fun _ => u) s (Algorithm.mask (rectangle rs cs s) A))

theorem blockNext_memory (rs cs : Fin m → Fin n) (hm : 0<m) (hT : 1<T) (hH : 2^M ≤ H)
    (η : ℝ) (A : Table n) (a : ℕ) (ha : a<T) (s : ScanState n T) (ht : s.time=a)
    (u : Orders n T K H M) :
    (blockNext rs cs hm hT hH η A a s u).memory =
      micro hH η (blockController rs cs hm hT A a s) s.memory (extendOrders u) (a*K) K := by
  have hh : stageTape (fun _ : Fin T => u) s.time = extendOrders u := by
    rw [ht]
    exact tape_at_phase (fun _ => u) ⟨a,ha⟩
  change micro hH η (blockController rs cs hm hT A a s) s.memory
    (stageTape (fun _ : Fin T => u) s.time) (s.time*K) K = _
  rw [hh,ht]

private def advance (L : Local n T K m (Wealth n T) Unit) (s : ScanState n T)
    (A : Table n) (d : Moves n K (Wealth n T)) :=
  L.algorithm.advance s d (Algorithm.mask (L.algorithm.lines d) A)

private theorem stage_succ (L : Local n T K m (Wealth n T) Unit) (A : Table n) (a : ℕ) :
    L.algorithm.stage A (a+1) = advance L (L.algorithm.stage A a) A (L.selections A a) := rfl

private theorem advance_carry (rs cs : Fin m → Fin n) (hm : 0<m) (hT : 1<T) (hH : 2^M ≤ H)
    (η : ℝ) (z : Ballots n T K H M) (s : ScanState n T) (A : Table n) (d : Moves n K (Wealth n T)) :
    advance (scanner rs cs hm hT hH η z) s A d = carry rs cs s A d := rfl

private theorem moves_phase (rs cs : Fin m → Fin n) (hm : 0<m) (hT : 1<T) (hH : 2^M ≤ H)
    (η : ℝ) (z : Ballots n T K H M) (s : ScanState n T) (A : Table n) :
    (scanner rs cs hm hT hH η z).algorithm.moves s A =
      phase rs cs hm hT hH η z s (Algorithm.mask (rectangle rs cs s) A) := rfl

private theorem next_at (rs cs : Fin m → Fin n) (hm : 0<m) (hT : 1<T) (hH : 2^M ≤ H)
    (η : ℝ) (A : Table n) (z : Ballots n T K H M) (a : Fin T)
    (s : ScanState n T) (ht : s.time = a) :
    let L := scanner rs cs hm hT hH η z
    blockNext rs cs hm hT hH η A a s (z a) = advance L s A (L.algorithm.moves s A) := by
  intro L
  let u := z a
  have same : stageTape (fun _ : Fin T => u) s.time = stageTape z s.time := by
    rw [ht]
    exact (tape_at_phase (fun _ => u) a).trans (tape_at_phase z a).symm
  exact (congrArg (carry rs cs s A)
      ((phase_congr rs cs hm hT hH η (fun _ => u) z s (Algorithm.mask (rectangle rs cs s) A) same).trans
        (moves_phase rs cs hm hT hH η z s A).symm)).trans
    (advance_carry rs cs hm hT hH η z s A _).symm

theorem blockNext_physical (rs cs : Fin m → Fin n) (hm : 0<m) (hT : 1<T) (hH : 2^M ≤ H)
    (η : ℝ) (A : Table n) (z : Ballots n T K H M) (a : Fin T) :
    let L := scanner rs cs hm hT hH η z
    blockNext rs cs hm hT hH η A a (L.algorithm.stage A a) (z a) =
      L.algorithm.stage A (a.val+1) := by
  intro L
  exact (next_at rs cs hm hT hH η A z a _ (L.stage_time A a)).trans (stage_succ L A a).symm

def initial (n T : ℕ) : ScanState n T :=
  ⟨0, ∅, ∅, fun _ _ => 0, fun _ _ => 0, ⟨fun _ => 1,fun _ => 1,()⟩⟩

/-- On the sampled path a transition has precisely the same state as the
scanner, including wealth carried forward and both sets of strict violations. -/
theorem stage_physical (rs cs : Fin m → Fin n) (hm : 0<m) (hT : 1<T) (hH : 2^M ≤ H)
    (η : ℝ) (A : Table n) (z : Ballots n T K H M) (a : ℕ) (ha : a ≤ T) :
    BlockStage.stepNat (blockNext rs cs hm hT hH η A) (initial n T)
      (BlockStage.streamNat z) a = (scanner rs cs hm hT hH η z).algorithm.stage A a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    have h : a<T := by omega
    let q : Fin T := ⟨a,h⟩
    change blockNext rs cs hm hT hH η A (0+a)
      (BlockStage.stepNat _ _ _ a) (BlockStage.streamNat z a) = _
    rw [Nat.zero_add, ih h.le]
    exact (show BlockStage.streamNat z a = z q from BlockStage.streamNat_fin z q) ▸
      blockNext_physical rs cs hm hT hH η A z q

def phaseCross (rs cs : Fin m → Fin n) (hm : 0<m) (hT : 1<T) (hH : 2^M ≤ H)
    (η B : ℝ) (A : Table n) (a : ℕ) (s : ScanState n T) (u : Orders n T K H M) : Prop :=
  ∃ k ≤ K, B < total (micro hH η (blockController rs cs hm hT A a s) s.memory
    (extendOrders u) (a*K) k)

theorem triggered_iff (rs cs : Fin m → Fin n) (hm : 0<m) (hT : 1<T) (hH : 2^M ≤ H)
    (η B : ℝ) (A : Table n) (z : Ballots n T K H M) :
    let L := scanner rs cs hm hT hH η z
    L.algorithm.triggered (crossTest rs cs hm hT hH η z B) A (T-1) ↔
      BlockStage.occurs (blockNext rs cs hm hT hH η A)
        (phaseCross rs cs hm hT hH η B A) T 0 (initial n T) z := by
  intro L
  rw [BlockStage.occurs_iff]
  have stage (a : Fin T) :
      crossTest rs cs hm hT hH η z B (L.algorithm.stage A a)
        (Algorithm.mask (L.algorithm.rectangle (L.algorithm.stage A a)) A) ↔
        phaseCross rs cs hm hT hH η B A a
          (BlockStage.stepNat (blockNext rs cs hm hT hH η A) (initial n T)
            (BlockStage.streamNat z) a) (z a) := by
    rw [stage_physical _ _ _ _ _ _ _ _ _ a.isLt.le]
    let s := L.algorithm.stage A a
    have ht : s.time = a := L.stage_time A a
    change (∃ k ≤ K, B < total (micro hH η (blockController rs cs hm hT A a s) s.memory
      (stageTape z s.time) (s.time*K) k)) ↔ _
    rw [ht,tape_at_phase]
    rfl
  constructor
  · rintro ⟨a,ha,h⟩
    exact ⟨⟨a,by omega⟩,(stage ⟨a,by omega⟩).mp h⟩
  · rintro ⟨a,h⟩
    exact ⟨a,by omega,(stage a).mpr h⟩

#print axioms triggered_iff
end
end Paper01.SingleLog.ScannerRawTape
