import SingleLog.CumulativeScan
import SingleLog.RoundedTrajectory

/-! The physical cumulative scan with the actual rounded specialist update
as its local selector. The same fixed ballot tape is used on every board. -/
namespace Paper01.SingleLog.ScannerSpecialists
open Finset RectangleRun CumulativeScan RoundedTrajectory PermutationSampler
open scoped Classical
noncomputable section

abbrev Copy (n T : ℕ) := Fin n × Fin T
abbrev Wealth (n T : ℕ) := RoundedTrajectory.State (Copy n T) Unit
abbrev Ballots (n T K H M : ℕ) := Fin T → Fin K → Pair (Copy n T) H M
variable {n T K H M m : ℕ}

def active (domain : Finset (Fin n)) (a : ℕ) : Finset (Copy n T) :=
  univ.filter fun p => p.1 ∈ domain ∧ p.2.val ≠ a

@[simp] theorem mem_active {domain : Finset (Fin n)} {a : ℕ} {p : Copy n T} :
    p ∈ active domain a ↔ p.1 ∈ domain ∧ p.2.val ≠ a := by simp [active]

theorem active_nonempty (domain : Finset (Fin n)) (dne : domain.Nonempty) (a : ℕ) (hT : 1<T) :
    (active (T:=T) domain a).Nonempty := by
  obtain ⟨i,hi⟩ := dne
  by_cases zero : a=0
  · exact ⟨(i,⟨1, hT⟩), mem_active.mpr ⟨hi, by simp [zero]⟩⟩
  · exact ⟨(i,⟨0, by omega⟩), mem_active.mpr ⟨hi, Ne.symm zero⟩⟩

/-- Clipping makes the step defined on arbitrary transcripts. It is the
identity at every entry of a legal board. -/
def payoff (A : Table n) (i j : Copy n T) : ℝ :=
  max 0 (min 1 (A (i.1,j.1) : ℝ))

theorem payoff_eq (A : Table n) (h : ∀ c, 0 ≤ A c ∧ A c ≤ 1) (i j : Copy n T) :
    payoff A i j = (A (i.1,j.1) : ℝ) := by
  have hi : (A (i.1,j.1):ℝ) ≤ 1 := by exact_mod_cast (h _).2
  have lo : (0:ℝ) ≤ A (i.1,j.1) := by exact_mod_cast (h _).1
  simp [payoff, min_eq_right hi, max_eq_right lo]

def phaseController (r c : Finset (Fin n)) (hr : r.Nonempty) (hc : c.Nonempty)
    (a : ℕ) (A : Table n) (hT : 1<T) : Controller (Copy n T) Unit where
  rows := fun _ _ => active r a
  cols := fun _ _ => active c a
  rows_ne := fun _ _ => active_nonempty r hr a hT
  cols_ne := fun _ _ => active_nonempty c hc a hT
  payoff := fun _ _ => payoff A
  unit_pay := fun _ _ _ _ => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  record := fun _ _ _ _ => ()

def pick (hH : 2^M ≤ H) (C : Controller (Copy n T) Unit) (a : ℕ) (s : Wealth n T)
    (p : Pair (Copy n T) H M) : Copy n T × Copy n T :=
  (choose hH (C.rows a s) (C.rows_ne a s) s.row p.1,
   choose hH (C.cols a s) (C.cols_ne a s) s.col p.2)

def micro (hH : 2^M ≤ H) (η : ℝ) (C : Controller (Copy n T) Unit) (start : Wealth n T)
    (tape : ℕ → Pair (Copy n T) H M) (offset : ℕ) : ℕ → Wealth n T
  | 0 => start
  | k+1 => step hH C η (offset+k) (micro hH η C start tape offset k) (tape k)

def stageTape (z : Ballots n T K H M) (t k : ℕ) : Pair (Copy n T) H M :=
  if ht : t<T then if hk : k<K then z ⟨t,ht⟩ ⟨k,hk⟩ else (1,1) else (1,1)

@[simp] theorem stageTape_fin (z : Ballots n T K H M) (t : Fin T) (k : Fin K) :
    stageTape z t k = z t k := by simp [stageTape, t.isLt, k.isLt]

def retained (seed : Fin m → Fin n) (found : Finset (Fin n)) :=
  support seed ∪ found

theorem retained_nonempty (seed : Fin m → Fin n) (found : Finset (Fin n)) (hm : 0<m) :
    (retained seed found).Nonempty := by
  let z : Fin m := ⟨0,hm⟩
  exact ⟨seed z,mem_union_left _ (mem_image.mpr ⟨z,mem_univ _,rfl⟩)⟩

def controller (rs cs : Fin m → Fin n) (hm : 0<m) (hT : 1<T)
    (s : CumulativeScan.State n T (Wealth n T)) (A : Table n) :=
  phaseController (retained rs s.rowViol) (retained cs s.colViol)
    (retained_nonempty _ _ hm) (retained_nonempty _ _ hm) s.time A hT

def trace (rs cs : Fin m → Fin n) (hm : 0<m) (hT : 1<T) (hH : 2^M ≤ H)
    (η : ℝ) (z : Ballots n T K H M) (s : CumulativeScan.State n T (Wealth n T))
    (A : Table n) (k : ℕ) : Wealth n T :=
  micro hH η (controller rs cs hm hT s A) s.memory (stageTape z s.time) (s.time*K) k

def chosen (rs cs : Fin m → Fin n) (hm : 0<m) (hT : 1<T) (hH : 2^M ≤ H)
    (η : ℝ) (z : Ballots n T K H M) (s : CumulativeScan.State n T (Wealth n T))
    (A : Table n) (k : Fin K) :=
  pick hH (controller rs cs hm hT s A) (s.time*K+k)
    (trace rs cs hm hT hH η z s A k) (stageTape z s.time k)

def phase (rs cs : Fin m → Fin n) (hm : 0<m) (hT : 1<T) (hH : 2^M ≤ H)
    (η : ℝ) (z : Ballots n T K H M) (s : CumulativeScan.State n T (Wealth n T))
    (A : Table n) : Moves n K (Wealth n T) where
  row := fun k => (chosen rs cs hm hT hH η z s A k).1.1
  col := fun k => (chosen rs cs hm hT hH η z s A k).2.1
  memory := trace rs cs hm hT hH η z s A K

def scanner (rs cs : Fin m → Fin n) (hm : 0<m) (hT : 1<T) (hH : 2^M ≤ H)
    (η : ℝ) (z : Ballots n T K H M) : Local n T K m (Wealth n T) Unit where
  rowSample := rs
  colSample := cs
  initial := ⟨fun _ => 1, fun _ => 1, ()⟩
  select := phase rs cs hm hT hH η z
  result := fun _ _ => ()
  defaultResult := ()

theorem choose_mem {I : Type*} [Fintype I] [DecidableEq I] (hH : 2^M ≤ H)
    (s : Finset I) (hs : s.Nonempty) (w : I → ℝ) (p : Ballot I (H*2^M)) :
    choose hH s hs w p ∈ s := by
  classical
  unfold RoundedTrajectory.choose
  split
  · rename_i hv
    let c := floorProfile s H w (FloorExpectation.ballot_counts s w hs hH hv).1
      (FloorExpectation.ballot_counts s w hs hH hv).2
    let win := PermTicketLaw.first (GroupedTickets.offered (H*2^M) c.copies)
      (GroupedTickets.offered_nonempty c.bounded c.positive) p
    change win.val.1 ∈ s
    have positive := GroupedTickets.mem_offered.mp win.property
    by_contra missing
    change win.val.2.val < GroupedTickets.floorCount s H w win.val.1 at positive
    simp [GroupedTickets.floorCount,missing] at positive
  · exact hs.choose_spec

theorem chosen_active (rs cs : Fin m → Fin n) (hm : 0<m) (hT : 1<T) (hH : 2^M ≤ H)
    (η : ℝ) (z : Ballots n T K H M) (s : CumulativeScan.State n T (Wealth n T))
    (A : Table n) (k : Fin K) :
    (chosen rs cs hm hT hH η z s A k).1 ∈ active (retained rs s.rowViol) s.time ∧
    (chosen rs cs hm hT hH η z s A k).2 ∈ active (retained cs s.colViol) s.time := by
  exact ⟨choose_mem hH _ _ _ _, choose_mem hH _ _ _ _⟩

/-- All paired physical actions, including in the last stage, belong to
the rectangle already paid for by this same scanner. -/
theorem inside (rs cs : Fin m → Fin n) (hm : 0<m) (hT : 1<T) (hH : 2^M ≤ H)
    (η : ℝ) (z : Ballots n T K H M) (A : Table n) (a : ℕ) (k : Fin K) :
    let L := scanner rs cs hm hT hH η z
    ((L.selections A a).row k, (L.selections A a).col k) ∈
      L.algorithm.rectangle (L.algorithm.stage A a) := by
  let L := scanner rs cs hm hT hH η z
  let s := L.algorithm.stage A a
  let h := chosen_active rs cs hm hT hH η z s (Algorithm.mask (L.algorithm.rectangle s) A) k
  exact mem_product.mpr ⟨(mem_active.mp h.1).1, (mem_active.mp h.2).1⟩

#print axioms inside
end
end Paper01.SingleLog.ScannerSpecialists
