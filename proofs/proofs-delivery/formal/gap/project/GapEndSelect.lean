import TightPool
import GapEndWeights

/-! The queue is consumed in proposal order. Its committed moves, as in
the ideal endpoint process, are stored most-recent-first. A proposal
slot's complete row is the only matrix data needed by this program. -/
namespace Paper01.GapEndSelect
open TightPool
noncomputable section
open scoped Classical

structure Seed where
  rowSeed : unitInterval
  gateSeed : unitInterval
  colSeed : unitInterval

abbrev Local (B n : ℕ) := List (Fin B × Fin n)
variable {n B : ℕ} [NeZero n]

def dist (k : ℝ) (score : Fin n → ℝ) : Dist n :=
  let wt := fun i => Real.exp (k * score i)
  have hs : 0 < ∑ i, wt i := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  ⟨fun i => wt i/(∑ i, wt i), fun i => (div_pos (Real.exp_pos _) hs).le, by
    rw [← Finset.sum_div]; exact div_self hs.ne'⟩

def rowDist (t : ℝ) (scores : Fin n → ℝ) : Dist n := dist (Real.log (1-t)) scores
def colDist (t : ℝ) (scores : Fin n → ℝ) : Dist n := dist (Real.log (1+t)) scores

theorem rowDist_val (A : GapEnd.Board n) (t : ℝ) (h : GapEnd.Hist n) (i : Fin n) :
    (rowDist t (GapEnd.rowScore A h)).val i = GapEnd.rowP A t h i := rfl
theorem colDist_val (A : GapEnd.Board n) (t : ℝ) (h : GapEnd.Hist n) (j : Fin n) :
    (colDist t (GapEnd.colScore A h)).val j = GapEnd.colP A t h j := rfl

def rows (t : ℝ) (scores : Fin n → ℝ) (u : Fin B → Seed) (i : Fin B) : Fin n :=
  one (rowDist t scores) (u i).rowSeed

def rowInc (R : Fin B → Fin n → ℝ) (h : Local B n) (i : Fin B) :=
  (h.map (fun ij => R i ij.2)).sum

def colInc (R : Fin B → Fin n → ℝ) (h : Local B n) (j : Fin n) :=
  (h.map (fun ij => R ij.1 j)).sum

def gate (t inc : ℝ) : unitInterval :=
  let a := Real.exp (Real.log (1-t)*inc)
  ⟨min 1 a, le_min (by norm_num) (Real.exp_pos _).le, min_le_left _ _⟩

theorem gate_val {t inc : ℝ} (ht : 0 ≤ t) (ht' : t < 1) (hi : 0 ≤ inc) :
    (gate t inc).val = Real.exp (Real.log (1-t)*inc) := by
  apply min_eq_right
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (Real.log_nonpos (by linarith) (by linarith)) hi)

def oneSlot (t : ℝ) (initialCol : Fin n → ℝ) (R : Fin B → Fin n → ℝ)
    (u : Fin B → Seed) (cap : ℕ) (h : Local B n) (i : Fin B) : Local B n :=
  if h.length < cap ∧ one (coinDist (gate t (rowInc R h i))) (u i).gateSeed = 0 then
    (i,one (colDist t (fun j => colInc R h j + initialCol j)) (u i).colSeed) :: h
  else h

def scan (t : ℝ) (initialCol : Fin n → ℝ) (R : Fin B → Fin n → ℝ)
    (u : Fin B → Seed) (cap : ℕ) (stack : List (Fin B)) (h : Local B n) : Local B n :=
  stack.foldl (oneSlot t initialCol R u cap) h

def select (t : ℝ) (initialCol : Fin n → ℝ) (R : Fin B → Fin n → ℝ)
    (u : Fin B → Seed) (cap : ℕ) : Local B n :=
  scan t initialCol R u cap (List.ofFn (fun i : Fin B => i)) []

theorem scan_le (t : ℝ) (initialCol : Fin n → ℝ) (R : Fin B → Fin n → ℝ)
    (u : Fin B → Seed) (cap : ℕ) (stack : List (Fin B)) (h : Local B n) (hc : h.length ≤ cap) :
    (scan t initialCol R u cap stack h).length ≤ cap := by
  induction stack generalizing h with
  | nil => exact hc
  | cons i is ih =>
    apply ih (oneSlot t initialCol R u cap h i)
    unfold oneSlot
    split
    next hh => simpa only [List.length_cons] using (show h.length+1 ≤ cap from hh.1)
    next => exact hc

theorem select_le (t : ℝ) (initialCol : Fin n → ℝ) (R : Fin B → Fin n → ℝ)
    (u : Fin B → Seed) (cap : ℕ) : (select t initialCol R u cap).length ≤ cap :=
  scan_le _ _ _ _ _ _ _ (Nat.zero_le _)

def actions (addr : Fin B → Fin n) (h : Local B n) : GapEnd.Hist n :=
  h.map (fun ij => (addr ij.1,ij.2))

omit [NeZero n] in
theorem incRow (A : GapEnd.Board n) (addr : Fin B → Fin n) (h : Local B n) (i : Fin B) :
    rowInc (fun k => A (addr k)) h i = GapEnd.rowScore A (actions addr h) (addr i) := by
  simp [rowInc,GapEnd.rowScore,actions,List.map_map,Function.comp_def]

omit [NeZero n] in
theorem incCol (A : GapEnd.Board n) (addr : Fin B → Fin n) (h : Local B n) (j : Fin n) :
    colInc (fun k => A (addr k)) h j = GapEnd.colScore A (actions addr h) j := by
  simp [colInc,GapEnd.colScore,actions,List.map_map,Function.comp_def]

#print axioms select_le
#print axioms incCol
end
end Paper01.GapEndSelect

