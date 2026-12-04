import Endpoint14.Calibration
import Endpoint14.Weights

/-! The two-leaf, length-two, binary-alphabet instance of Appendix I.14.
The two secrets are arbitrary binary words encoded from 00 to 11.
Both words act by bitwise exclusive-or on their four candidate columns.
The row locations match the explicit two-site buckets of the finite check. -/

namespace Endpoint14.TreeInstance

open HiddenPath Phase Calibration

abbrev CoreRow := Fin 14
abbrev CoreCol := Fin 11
abbrev Secret := Fin 4 × Fin 4

private def signs (plus minus : List ℕ) (i : CoreRow) : Entry :=
  if i.val ∈ plus then .pos else if i.val ∈ minus then .neg else .zero

/-- Markers 0,1; root 2; leaves 3,4. The successive secret rows in their
two-site buckets are 5,8,9,12. Row 13 represents a background row. Columns
0 through 7 enumerate words by segment; 8,9 attach leaves and 10 branches. -/
def canonical (strong : Bool) (i : CoreRow) (j : CoreCol) : Entry :=
  match j.val with
  | 0 => signs [0,8] [2] i
  | 1 => signs [0,5] [2] i
  | 2 | 3 => signs [0] [] i
  | 4 => signs (if strong then [1,12] else [1]) [8] i
  | 5 => signs [1,9] [8] i
  | 6 | 7 => signs [1] [] i
  | 8 => signs [3] [0] i
  | 9 => signs [4] [1] i
  | _ => signs [2] [3,4] i

private def strongRows : CoreRow → ℚ :=
  ![1,1,5,2,2,5,0,0,5,5,0,0,5,0]

private def strongCols : CoreCol → ℚ := ![3,1,3,0,1,1,5,0,6,6,5]
private def weakRows (i : CoreRow) : ℚ := if i.val = 13 then 5 else 0
private def weakCols : CoreCol → ℚ := ![1,0,0,0,1,0,0,0,1,1,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem canonical_strong : HasValue (fun i j => (canonical true i j).pay) (1/31) := by
  apply Weights.certificate_of_raw_bounds _ strongRows strongCols _ _ 31 1
  all_goals decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem canonical_weak : HasValue (fun i j => (canonical false i j).pay) 0 := by
  rw [show (0 : ℚ) = 0/5 by norm_num]
  apply Weights.certificate_of_raw_bounds _ weakRows weakCols _ _ 5 0
  all_goals decide +kernel

/-- XOR turns equality of each candidate bit with its true bit into
equality with zero; it leaves both segment and calibration columns fixed
as sets. The reduced residues are already below four. -/
def wordPerm (s : Secret) (j : CoreCol) : CoreCol :=
  if j.val < 4 then ⟨(j.val ^^^ s.1.val) % 4, by omega⟩
  else if j.val < 8 then ⟨4 + ((j.val - 4) ^^^ s.2.val) % 4, by omega⟩
  else j

theorem wordPerm_involutive : ∀ (s : Secret) (j : CoreCol),
    wordPerm s (wordPerm s j) = j := by decide

def core (s : Secret) (strong : Bool) (i : CoreRow) (j : CoreCol) : Entry :=
  canonical strong i (wordPerm s j)

private theorem canonical_difference : ∀ i j, canonical false i j ≠ canonical true i j ↔
    i = 12 ∧ j = 4 := by decide

private theorem terminal_word : ∀ (s : Secret) (j : CoreCol),
    wordPerm s j = 4 ↔ j.val = 4 + s.2.val := by decide

/-- Only the last row of the matching candidate in the last segment changes. -/
theorem core_difference (s : Secret) (i : CoreRow) (j : CoreCol) :
    core s false i j ≠ core s true i j ↔ i = 12 ∧ j.val = 4 + s.2.val := by
  rw [core, core, canonical_difference, terminal_word]

/-- A surjective reindexing with specified sections transports both sides
of the saddle certificate, also when some actions are repeated. -/
private theorem lift_value {I J I' J' : Type}
    [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
    (A : I → J → ℚ) (rr : I' → I) (cc : J' → J)
    (ri : I → I') (ci : J → J') (hr : ∀ i, rr (ri i) = i)
    (hc : ∀ j, cc (ci j) = j) {v : ℚ} (hv : HasValue A v) :
    HasValue (fun i j => A (rr i) (cc j)) v := by
  obtain ⟨x,y,hx,hy⟩ := hv
  refine ⟨Weights.push x ri, Weights.push y ci, ?_, ?_⟩
  · intro j
    simpa only [Weights.payoff_push, hr] using hx (cc j)
  · intro i
    simpa only [Weights.payoff_push, hc] using hy (rr i)

private theorem core_value (s : Secret) (strong : Bool) {v : ℚ}
    (hv : HasValue (fun i j => (canonical strong i j).pay) v) :
    HasValue (fun i j => (core s strong i j).pay) v := by
  exact lift_value (fun i j => (canonical strong i j).pay)
    (id : CoreRow → CoreRow) (wordPerm s) id (wordPerm s)
    (fun _ => rfl) (wordPerm_involutive s) hv

theorem binary_values (s : Secret) :
    HasValue (binaryBoard (withUnits (core s false) 3)) (1/2) ∧
    HasValue (binaryBoard (withUnits (core s true) 3)) (35/68) := by
  have h := binary_strong_and_weak (core s false) (core s true) 31 (by decide) 3
    (core_value s false canonical_weak) (core_value s true canonical_strong)
  exact ⟨h.1, by convert h.2 using 1; norm_num⟩

/-- Eighteen logical rows: positions 13..15 are units and 16,17 are
ordinary. Eighteen logical columns: 0..10 are core columns and the
remaining seven cycle through the three unit columns. -/
def rowOf (i : Fin 18) : CoreRow ⊕ Fin 3 :=
  if h : i.val < 13 then .inl ⟨i.val, by omega⟩
  else if h' : i.val < 16 then .inr ⟨i.val - 13, by omega⟩
  else .inl 13

def colOf (j : Fin 18) : CoreCol ⊕ Fin 3 :=
  if h : j.val < 11 then .inl ⟨j.val,h⟩
  else .inr ⟨(j.val - 11) % 3, by omega⟩

private def rowSite : CoreRow ⊕ Fin 3 → Fin 18
  | .inl i => if i.val < 13 then ⟨i.val, by omega⟩ else 16
  | .inr i => ⟨13 + i.val, by omega⟩

private def colSite : CoreCol ⊕ Fin 3 → Fin 18
  | .inl j => ⟨j.val, by omega⟩
  | .inr j => ⟨11 + j.val, by omega⟩

private theorem row_section : ∀ i, rowOf (rowSite i) = i := by decide
private theorem col_section : ∀ j, colOf (colSite j) = j := by decide

def physical (s : Secret) (strong : Bool) (i j : Fin 18 × Bool) : ℚ :=
  binaryBoard (withUnits (core s strong) 3) (rowOf i.1, i.2) (colOf j.1, j.2)

private theorem physical_value (s : Secret) (strong : Bool) {v : ℚ}
    (h : HasValue (binaryBoard (withUnits (core s strong) 3)) v) :
    HasValue (physical s strong) v := by
  apply lift_value _ (Prod.map rowOf id) (Prod.map colOf id)
    (Prod.map rowSite id) (Prod.map colSite id) _ _ h
  · rintro ⟨i,b⟩
    simp [Prod.map, row_section]
  · rintro ⟨j,b⟩
    simp [Prod.map, col_section]

/-- Exact values of the actual 36-by-36 binary matrices, uniformly over
the 16 choices of the hidden words. -/
theorem physical_values (s : Secret) :
    HasValue (physical s false) (1/2) ∧ HasValue (physical s true) (35/68) :=
  ⟨physical_value s false (binary_values s).1, physical_value s true (binary_values s).2⟩

theorem physical_binary (s : Secret) (strong : Bool) (i j : Fin 18 × Bool) :
    physical s strong i j = 0 ∨ physical s strong i j = 1 :=
  binary_board_entries _ _ _

end Endpoint14.TreeInstance
