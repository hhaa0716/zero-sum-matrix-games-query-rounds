import NearBoardGame

/-! An outer column prefix in the hidden-shell lower bound. Inside the
prefix the entries are the original Section 10 board. Outside it they
are one. The new prefix cuts the first shell strictly above its inner
endpoint. In particular all deeper shells are unchanged. -/

namespace Paper01.GuardPayoffs

open Finset HiddenPath HiddenPath.Search Paper01.Upper IntervalSolver NearBoards

variable {n r : ℕ} {t : ℕ → ℕ}

def guard (r : ℕ) (t : ℕ → ℕ) (k : ℕ) (row col : Equiv.Perm (Fin n)) (b : Bool)
    (i j : Fin n) : ℚ :=
  if (col.symm j).val < k then board r t row col b i j else 1

theorem guard_binary (k : ℕ) (row col : Equiv.Perm (Fin n)) (b : Bool) (i j : Fin n) :
    guard r t k row col b i j = 0 ∨ guard r t k row col b i j = 1 := by
  unfold guard
  split
  · exact binary _ _ _ _ _ _ _
  · exact Or.inr rfl

/-- For the first simultaneous batch, answering zero inside and one outside
the prefix can disagree only on a marked row inside the new prefix. -/
theorem first_discrepancy (k : ℕ) (row col : Equiv.Perm (Fin n)) (b : Bool) (i j : Fin n)
    (hm : guard r t k row col b i j ≠ (if (col.symm j).val < k then 0 else 1)) :
    (row.symm i).val < r ∧ (col.symm j).val < k := by
  by_cases hj : (col.symm j).val < k
  · refine ⟨?_,hj⟩
    by_contra! hr
    have hrow : ¬(row.symm i).val < r := by omega
    have hlast : (row.symm i).val+1 ≠ r := by omega
    simp [guard,hj,board_eq,hrow,hlast] at hm
  · simp [guard,hj] at hm

theorem board_le_guard (k : ℕ) (row col : Equiv.Perm (Fin n)) (b : Bool) (i j : Fin n) :
    board r t row col b i j ≤ guard r t k row col b i j := by
  unfold guard
  split
  · rfl
  · exact (unit _ _ _ _ _ _ _).2

private def mapStrategy {m : ℕ} (p : Strategy (Fin m)) (f : Fin m → Fin m) : Strategy (Fin m) where
  weight j := ∑ u, if f u = j then p.weight u else 0
  nonneg j := sum_nonneg fun u _ => by split_ifs <;> first | exact p.nonneg u | rfl
  total := by rw [sum_comm]; simpa using p.total

private theorem payoff_map {m : ℕ} (p : Strategy (Fin m)) (f : Fin m → Fin m) (g : Fin m → ℚ) :
    payoff (mapStrategy p f) g = payoff p (fun j => g (f j)) := by
  simp only [payoff,mapStrategy,sum_mul]
  rw [sum_comm]
  simp [ite_mul]

/-- Every column of the first shell has the same old payoff vector,
including the endpoint at rank t 1. -/
private theorem outer_entry (ht : Thresholds n r t) (row col : Equiv.Perm (Fin n))
    (b : Bool) (i j : Fin n) (hj : t 1 ≤ (col.symm j).val) :
    board r t row col b i j = if (row.symm i).val = 0 then 1 else 0 := by
  rw [board_eq]
  congr 1
  apply propext
  have hr := ht.positive
  have hterm := ht.mono (show 1 ≤ r by omega) (le_refl r)
  rw [ht.last] at hterm
  constructor
  · rintro (⟨hl,_,hu⟩ | ⟨_,_,hu⟩)
    · by_contra! ne
      have lower := ht.mono (show 1 ≤ (row.symm i).val by omega) hl.le
      omega
    · rw [ht.last] at hu
      omega
  · intro e
    rw [e]
    exact Or.inl ⟨hr,hj,ht.start ▸ (col.symm j).isLt⟩

/-- The guard preserves any rational saddle certificate of the old binary
board. Move column mass outside the active prefix to the first-shell
endpoint, and retain the old row strategy. -/
theorem lift_value (ht : Thresholds n r t) {k : ℕ} (inner : t 1 < k) (fit : k ≤ n)
    (row col : Equiv.Perm (Fin n)) (b : Bool) {v : ℚ} (hv : HasValue (board r t row col b) v) :
    HasValue (guard r t k row col b) v := by
  obtain ⟨x,y,hx,hy⟩ := hv
  let anchor : Fin n := col ⟨t 1,inner.trans_le fit⟩
  let toCore (j : Fin n) := if (col.symm j).val < k then j else anchor
  have matchEntry (i j : Fin n) : guard r t k row col b i (toCore j) = board r t row col b i j := by
    by_cases mem : (col.symm j).val < k
    · simp [toCore,mem,guard]
    · have ha : (col.symm anchor).val = t 1 := by simp [anchor]
      have hcore : (col.symm anchor).val < k := ha ▸ inner
      simp only [toCore,mem,if_false,guard,hcore,if_true]
      rw [outer_entry ht row col b i anchor (by omega),outer_entry ht row col b i j (by omega)]
  refine ⟨x,mapStrategy y toCore,?_,?_⟩
  · intro j
    apply (hx j).trans
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (board_le_guard k row col b i j) (x.nonneg i)
  · intro i
    rw [payoff_map]
    simpa only [matchEntry] using hy i

variable [NeZero n]

theorem guard_values (ht : Thresholds n r t) {k : ℕ} (inner : t 1 < k) (fit : k ≤ n)
    (row col : Equiv.Perm (Fin n)) :
    HasValue (guard r t k row col false) 0 ∧ HasValue (guard r t k row col true) (1/(r:ℚ)) :=
  ⟨lift_value ht inner fit row col false (weak_value ht row col),
   lift_value ht inner fit row col true (strong_value ht row col)⟩

theorem guard_separated (ht : Thresholds n r t) {k : ℕ} (inner : t 1 < k) (fit : k ≤ n)
    (row col : Equiv.Perm (Fin n)) (ε z : ℝ) (sep : 2*ε < 1/(r:ℝ)) :
    NearModel.Good (guard r t k row col false) ε .value z →
      ¬ NearModel.Good (guard r t k row col true) ε .value z := by
  intro weak strong
  obtain ⟨vw,vs⟩ := guard_values ht inner fit row col
  change |z-gameValue (fun i j => (guard r t k row col false i j:ℝ))| ≤ ε at weak
  change |z-gameValue (fun i j => (guard r t k row col true i j:ℝ))| ≤ ε at strong
  rw [OutputMatch.certified_value vw] at weak
  rw [OutputMatch.certified_value vs] at strong
  push_cast at weak strong
  linarith [(abs_le.mp weak).2,(abs_le.mp strong).1]

theorem guard_gap_mass (ht : Thresholds n r t) {k : ℕ} (hk : 0 < k)
    (row col : Equiv.Perm (Fin n)) (s : ℝ) (x y : Mixed (Fin n))
    (good : NearModel.Good (guard r t k row col false) s .gap (x,y)) :
    1-(r:ℝ)*s ≤ y.weight (col 0) := by
  let A := fun i j => (guard r t k row col false i j : ℝ)
  let X := OutputMatch.upperModelStrategy x
  let Y := OutputMatch.upperModelStrategy y
  let high := univ.sup' univ_nonempty (fun i => IntervalSolver.mean Y (A i))
  let low := univ.inf' univ_nonempty (fun j => IntervalSolver.mean X (fun i => A i j))
  change high - low ≤ s at good
  have lowBound : low ≤ 0 := by
    have L := inf'_le (fun j => IntervalSolver.mean X (fun i => A i j)) (mem_univ (col 0))
    have z : IntervalSolver.mean X (fun i => A i (col 0)) = 0 := by
      simp [IntervalSolver.mean,A,guard,hk,weak_terminal ht]
    exact L.trans_eq z
  apply terminal_of_rows ht row col s y
  intro i
  have hle : Search.mean y (fun j => (board r t row col false i j:ℝ)) ≤ IntervalSolver.mean Y (A i) := by
    apply sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (y.nonneg j)
    change (board r t row col false i j : ℝ) ≤ (guard r t k row col false i j : ℝ)
    exact_mod_cast board_le_guard (r := r) (t := t) k row col false i j
  have upper : IntervalSolver.mean Y (A i) ≤ high :=
    le_sup' (fun z => IntervalSolver.mean Y (A z)) (mem_univ i)
  linarith

#print axioms first_discrepancy
#print axioms guard_values
#print axioms guard_separated
#print axioms guard_gap_mass

end Paper01.GuardPayoffs
