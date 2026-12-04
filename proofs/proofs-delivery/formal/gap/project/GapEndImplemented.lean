import GapEndProtocol
import GapEndSelect

/-! A transcript-implemented, variable-length queue of endpoint MW pairs.
The complete score arrays needed for the next proposal law and for the
observable saddle certificate are reconstructed from purchased lines. -/
namespace Paper01.GapEndImplemented
open Paper01.GapEndSelect
open BinaryReduction.FrontTwoBatch
noncomputable section
open scoped Classical
variable {n B m : ℕ} [NeZero n]

structure State (n : ℕ) where
  hist : GapEnd.Hist n
  rScore : Fin n → ℝ
  cScore : Fin n → ℝ

def start (n : ℕ) : State n := ⟨[],0,0⟩

def raw (A : Board n) : GapEnd.Board n := fun i j => (A (i,j) : ℝ)

def truth (A : Board n) (h : GapEnd.Hist n) : State n :=
  ⟨h,GapEnd.rowScore (raw A) h,GapEnd.colScore (raw A) h⟩

structure Mid (n m : ℕ) where
  old : State n
  newMoves : GapEnd.Hist n
  short : newMoves.length ≤ m
  cScore : Fin n → ℝ

def choose (t : ℝ) (T m : ℕ) (s : State n) (u : Fin B → Seed)
    (readRows : Fin B → Fin n → ℚ) : Mid n m :=
  let R := fun i j => (readRows i j : ℝ)
  let c := min m (T-s.hist.length)
  let h := select t s.cScore R u c
  let moves := actions (rows t s.rScore u) h
  have hs : moves.length ≤ m := by
    simp only [moves,actions,List.length_map]
    exact (select_le t s.cScore R u c).trans (Nat.min_le_left ..)
  ⟨s,moves,hs,fun j => colInc R h j + s.cScore j⟩

def colAt (v : Mid n m) (k : Fin m) : Fin n :=
  (v.newMoves[k.val]?.map Prod.snd).getD 0

def finish (v : Mid n m) (C : Fin n → Fin m → ℚ) : State n :=
  ⟨v.newMoves++v.old.hist, fun i =>
    (List.ofFn (fun u : Fin v.newMoves.length =>
      (C i ⟨u.val,(u.isLt.trans_le v.short)⟩ : ℝ))).sum + v.old.rScore i,
    v.cScore⟩

def kernel (n : ℕ) [NeZero n] (B m T : ℕ) (t : ℝ) (z : ℕ → Fin B → Seed) :
    GapEndProtocol.Kernel n B m (State n) (Mid n m) where
  initial := start n
  rows r s := rows t s.rScore (z r)
  select r s R := choose t T m s (z r) R
  cols _ v := colAt v
  finish _ v C := finish v C

def newHist (A : Board n) (t : ℝ) (T m : ℕ) (z : Fin B → Seed) (g : GapEnd.Hist n) :
    GapEnd.Hist n :=
  let s := truth A g
  let a := rows t s.rScore z
  actions a (select t s.cScore (fun k => raw A (a k)) z (min m (T-g.length)))

theorem newHist_cap (A : Board n) (t : ℝ) (T m : ℕ) (z : Fin B → Seed) (g : GapEnd.Hist n) :
    (newHist A t T m z g).length ≤ min m (T-g.length) := by
  simpa only [newHist,actions,List.length_map] using
    select_le t (truth A g).cScore
      (fun k => raw A (rows t (truth A g).rScore z k)) z (min m (T-g.length))

theorem cost_rows (v : Mid n m) (A : Board n) (i : Fin n) :
    (List.ofFn (fun u : Fin v.newMoves.length =>
      (A (i,colAt v ⟨u.val,(u.isLt.trans_le v.short)⟩) : ℝ))).sum =
    GapEnd.rowScore (raw A) v.newMoves i := by
  apply congrArg List.sum
  rw [← List.ofFn_getElem_eq_map v.newMoves (fun z => raw A i z.2)]
  congr 1
  funext u
  simp [colAt,u.isLt,raw]

def outer (A : Board n) (t : ℝ) (T m : ℕ) (z : ℕ → Fin B → Seed) : ℕ → GapEnd.Hist n
  | 0 => []
  | r+1 =>
    let g := outer A t T m z r
    newHist A t T m (z r) g ++ g

theorem outer_cap (A : Board n) (t : ℝ) (T m : ℕ) (z : ℕ → Fin B → Seed) (H : ℕ) :
    (outer A t T m z H).length ≤ T := by
  induction H with
  | zero => simp [outer]
  | succ r ih =>
    have hh := (newHist_cap A t T m (z r) (outer A t T m z r)).trans (Nat.min_le_right ..)
    simp only [outer,List.length_append]
    omega

theorem next (A : Board n) (t : ℝ) (T m : ℕ) (z : ℕ → Fin B → Seed)
    (r : ℕ) (g : GapEnd.Hist n) :
    GapEndProtocol.next (kernel n B m T t z) A r (truth A g) =
    truth A (newHist A t T m (z r) g ++g) := by
  let s := truth A g
  let a := rows t s.rScore (z r)
  let v := choose t T m s (z r) (fun k j => A (a k,j))
  have hv : v.newMoves = newHist A t T m (z r) g := rfl
  change finish v (fun i k => A (i,colAt v k)) = _
  rw [← hv]
  unfold finish truth
  congr 1
  · funext i
    rw [cost_rows]
    simp only [GapEnd.rowScore,List.map_append,List.sum_append]
    rfl
  · funext j
    change colInc (fun k => raw A (a k))
      (select t s.cScore (fun k => raw A (a k)) (z r) (min m (T-g.length))) j +
      GapEnd.colScore (raw A) g j = _
    rw [incCol]
    simp only [GapEnd.colScore,List.map_append,List.sum_append]
    rfl

theorem iterate (A : Board n) (t : ℝ) (T m : ℕ) (z : ℕ → Fin B → Seed) (H : ℕ) :
    GapEndProtocol.iterate (kernel n B m T t z) A H = truth A (outer A t T m z H) := by
  induction H with
  | zero => rfl
  | succ r ih =>
    rw [GapEndProtocol.iterate,ih,outer]
    exact next A t T m z r _

/-- The same actual rule for every rational table. This deterministic
theorem also covers tapes on which the simulation ends before T moves. -/
theorem actual (A : Board n) (t : ℝ) (T m : ℕ) (z : ℕ → Fin B → Seed) (H : ℕ) :
    let K := kernel n B m T t z
    let tr := Adaptive.run (GapEndProtocol.rule K) (fun _ => A) (2*H)
    tr.length = 2*H ∧ Adaptive.queryCount tr ≤ min (n^2) (H*(2*n*B+2*n*m)) ∧
      GapEndProtocol.readout K H tr = truth A (outer A t T m z H) := by
  obtain ⟨len,paid,replay⟩ := GapEndProtocol.actual (kernel n B m T t z) A H
  exact ⟨len,paid,replay.trans (iterate A t T m z H)⟩

#print axioms actual
#print axioms outer_cap
end
end Paper01.GapEndImplemented
