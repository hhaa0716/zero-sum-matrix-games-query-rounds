import Endpoint14.OneBoard
import Endpoint14.SquareLayout
import Endpoint14.LayoutIndices
import Endpoint14.Dedup

/-! Public padding, phase encoding, and exact physical purchases for the
single-positive-entry dictionary in Appendix I.14. Every regular column
keeps its unique positive logical row; spare rows are background. -/
namespace Endpoint14.OnePhysical

open WordFamily Phase OneBoard
open scoped Classical

noncomputable section

variable {k R m n : ℕ}

def extBoard (slot : Fin (2*(k+2)) → Fin R) (s : Word (k+1) m) (b : Bool) :
    Option (OneBoard.Row k R) → OneBoard.Col k m → Entry
  | none, _ => .zero
  | some r, c => OneBoard.board slot s b r c

def matrix (slot : Fin (2*(k+2)) → Fin R) (s : Word (k+1) m) (b : Bool)
    (rp : Fin n → Option (OneBoard.Row k R) × Bool)
    (cp : Fin n → OneBoard.Col k m × Bool) : Fin n → Fin n → ℚ :=
  fun i j => binaryBoard (extBoard slot s b) (rp i) (cp j)

def rowMap (rf : Fintype.card (Option (OneBoard.Row k R)) ≤ n/2) :
    Fin n → Option (OneBoard.Row k R) × Bool :=
  SquareLayout.paired (SquareLayout.logicalRow none rf) (none,false)

def colMap (dummy : OneBoard.Col k m) (cf : Fintype.card (OneBoard.Col k m) ≤ n/2) :
    Fin n → OneBoard.Col k m × Bool :=
  SquareLayout.paired (SquareLayout.logicalRow dummy cf) (dummy,false)

theorem rowMap_surjective (rf : Fintype.card (Option (OneBoard.Row k R)) ≤ n/2) :
    Function.Surjective (rowMap rf) :=
  SquareLayout.paired_surjective _ _ (SquareLayout.logicalRow_surjective _ rf)

theorem colMap_surjective (dummy : OneBoard.Col k m) (cf : Fintype.card (OneBoard.Col k m) ≤ n/2) :
    Function.Surjective (colMap dummy cf) :=
  SquareLayout.paired_surjective _ _ (SquareLayout.logicalRow_surjective _ cf)

theorem row_card (k R : ℕ) :
    Fintype.card (Option (OneBoard.Row k R)) = 2*(k+2)*R+1 := by
  simp [OneBoard.Row]

theorem col_card (k m : ℕ) :
    Fintype.card (OneBoard.Col k m) = (k+3)*m^(k+1) := by
  simp [OneBoard.Col,WordFamily.Column,WordFamily.Word,Nat.mul_comm]

/-- The odd last coordinate duplicates one fixed phase of the designated
background row or column. Both designated indices are chosen before play. -/
theorem padding_copies (dummy : OneBoard.Col k m)
    (rf : Fintype.card (Option (OneBoard.Row k R)) ≤ n/2)
    (cf : Fintype.card (OneBoard.Col k m) ≤ n/2) :
    ∃ rr cc : Fin (n/2),
      (∀ i : Fin n, n/2 ≤ i.val/2 →
        rowMap rf i = rowMap rf (SquareLayout.pairIndex rr false)) ∧
      (∀ j : Fin n, n/2 ≤ j.val/2 →
        colMap dummy cf j = colMap dummy cf (SquareLayout.pairIndex cc false)) := by
  obtain ⟨rr,hr⟩ := SquareLayout.logicalRow_surjective none rf none
  obtain ⟨cc,hc⟩ := SquareLayout.logicalRow_surjective dummy cf dummy
  refine ⟨rr,cc,?_,?_⟩
  · intro i h
    simp only [rowMap,SquareLayout.paired_unpaired _ _ _ h,SquareLayout.paired_pairIndex,hr]
  · intro j h
    simp only [colMap,SquareLayout.paired_unpaired _ _ _ h,SquareLayout.paired_pairIndex,hc]

theorem matrix_binary (slot : Fin (2*(k+2)) → Fin R) (s : Word (k+1) m) (b : Bool)
    (rp : Fin n → Option (OneBoard.Row k R) × Bool) (cp : Fin n → OneBoard.Col k m × Bool)
    (i j : Fin n) : matrix slot s b rp cp i j = 0 ∨ matrix slot s b rp cp i j = 1 :=
  binary_board_entries _ _ _

theorem ext_single (slot : Fin (2*(k+2)) → Fin R) (s : Word (k+1) m) (b : Bool)
    (c : OneBoard.Col k m) : ∃ hit : OneBoard.Row k R, ∀ r : Option (OneBoard.Row k R),
      extBoard slot s b r c = if r = some hit then .pos else .zero := by
  obtain ⟨hit,one⟩ := OneBoard.board_single slot s b c
  refine ⟨hit,?_⟩
  intro r
  cases r with
  | none => rfl
  | some r => simpa only [extBoard,Option.some.injEq] using one r

/-- Every column of the padded dictionary pays +1 on precisely one logical
row. Extra logical rows all represent the public background. -/
theorem logical_single (slot : Fin (2*(k+2)) → Fin R) (s : Word (k+1) m) (b : Bool)
    (rf : Fintype.card (Option (OneBoard.Row k R)) ≤ n/2) (c : OneBoard.Col k m) :
    ∃ h : Fin (n/2), ∀ i, extBoard slot s b (SquareLayout.logicalRow none rf i) c =
      if i = h then .pos else .zero := by
  classical
  obtain ⟨hit,at_hit⟩ := ext_single slot s b c
  obtain ⟨h,hh,uni⟩ := SquareLayout.nonpad_row_unique none rf (some hit) (by simp)
  refine ⟨h,fun i => ?_⟩
  have eq : SquareLayout.logicalRow none rf i = some hit ↔ i = h :=
    ⟨fun he => uni i he,fun he => he ▸ hh⟩
  rw [at_hit]
  by_cases hi : i = h
  · rw [if_pos (eq.mpr hi),if_pos hi]
  · rw [if_neg (mt eq.mp hi),if_neg hi]

/-- In every physical column a flip must occur at the one positive
logical row and at the phase opposite the given physical column. -/
theorem column_flips (slot : Fin (2*(k+2)) → Fin R) (s : Word (k+1) m) (b : Bool)
    (rf : Fintype.card (Option (OneBoard.Row k R)) ≤ n/2)
    (cp : Fin n → OneBoard.Col k m × Bool) (j : Fin n) :
    (∑ i : Fin n, if matrix slot s b (rowMap rf) cp i j ≠
        bit .zero (rowMap rf i).2 (cp j).2 then 1 else (0:ℕ)) ≤ 1 := by
  classical
  obtain ⟨h,one⟩ := logical_single slot s b rf (cp j).1
  have opposite (p q : Bool) (bad : bit .pos p q ≠ bit .zero p q) : p = !q := by
    cases p <;> cases q <;> first | rfl | exact False.elim (bad rfl)
  have only_site (i : Fin n)
      (bad : matrix slot s b (rowMap rf) cp i j ≠ bit .zero (rowMap rf i).2 (cp j).2) :
      i = SquareLayout.pairIndex h (!(cp j).2) := by
    by_cases paired : i.val/2 < n/2
    · obtain ⟨l,p,rfl⟩ := SquareLayout.exists_pairIndex i paired
      change bit (extBoard slot s b (rowMap rf _).1 (cp j).1) (rowMap rf _).2 (cp j).2 ≠
        bit .zero (rowMap rf _).2 (cp j).2 at bad
      simp only [rowMap,SquareLayout.paired_pairIndex,one] at bad
      by_cases eq : l = h
      · subst l
        rw [if_pos rfl] at bad
        exact congrArg (SquareLayout.pairIndex h) (opposite p (cp j).2 bad)
      · rw [if_neg eq] at bad
        exact False.elim (bad rfl)
    · have bg : rowMap rf i = (none,false) :=
        SquareLayout.paired_unpaired _ _ i (Nat.le_of_not_gt paired)
      exact False.elim (bad (by simp only [matrix,binaryBoard,bg,extBoard]))
  rw [Finset.sum_boole]
  apply Finset.card_le_one.mpr
  intro i hi i' hi'
  exact (only_site i (Finset.mem_filter.mp hi).2).trans
    (only_site i' (Finset.mem_filter.mp hi').2).symm

private def someRow (I : Type) : I ↪ Option I := ⟨some,fun _ _ h => Option.some.inj h⟩

private theorem ext_value (slot : Fin (2*(k+2)) → Fin R) (s : Word (k+1) m)
    (b : Bool) {v : ℚ} (hv : 0 ≤ v)
    (h : HiddenPath.HasValue (fun i j => (OneBoard.board slot s b i j).pay) v) :
    HiddenPath.HasValue (fun i j => (extBoard slot s b i j).pay) v := by
  classical
  let f := someRow (OneBoard.Row k R)
  let A := fun i j => (OneBoard.board slot s b i j).pay
  have same : (fun i j => (extBoard slot s b i j).pay) = TreeWeights.placeRows f A := by
    funext r c
    cases r with
    | none => simp [extBoard,Entry.pay,TreeWeights.placeRows,f,someRow]
    | some r => exact (TreeWeights.placeRows_at f A r c).symm
  rw [same]
  exact TreeWeights.placeRows_value f A hv h

def value (k : ℕ) (b : Bool) : ℚ :=
  if b then (1+1/(2*((k+2:ℕ):ℚ)))/2 else (1+1/((k+2:ℕ):ℚ))/2

/-- The code and the word both remain public labels when duplicated. Every
row and every column of the padded game is compared in this certificate. -/
theorem square_value (hm : 2 ≤ m) (slot : Fin (2*(k+2)) → Fin R)
    (s : Word (k+1) m) (b : Bool) (dummy : OneBoard.Col k m)
    (rf : Fintype.card (Option (OneBoard.Row k R)) ≤ n/2)
    (cf : Fintype.card (OneBoard.Col k m) ≤ n/2) :
    HiddenPath.HasValue (matrix slot s b (rowMap rf) (colMap dummy cf)) (value k b) := by
  apply PhysicalTree.surjective_value _ _ _ (rowMap_surjective rf) (colMap_surjective dummy cf)
  have val := OneBoard.logical_value hm slot s b
  cases b with
  | false => exact binary_value _ (ext_value slot s false (by positivity) val)
  | true => exact binary_value _ (ext_value slot s true (by positivity) val)

theorem value_gap (k : ℕ) : value k false - value k true = 1/(4*((k+2:ℕ):ℚ)) := by
  change (1+1/((k+2:ℕ):ℚ))/2 - (1+1/(2*((k+2:ℕ):ℚ)))/2 = _
  have pos : ((k+2:ℕ):ℚ) ≠ 0 := by positivity
  field_simp
  ring

section Replay

open Paper01.Adaptive ReplayPhase Phase



abbrev CoreCell (k R m : ℕ) := OneBoard.Row k R × OneBoard.Col k m

def coreOracle (slot : Fin (2*(k+2)) → Fin R) (s : WordFamily.Word (k+1) m)
    (b : Bool) (q : CoreCell k R m) : ℚ := (OneBoard.board slot s b q.1 q.2).pay

private def probe (backup : OneBoard.Row k R) (r : Option (OneBoard.Row k R) × Bool)
    (c : OneBoard.Col k m × Bool) : CoreCell k R m :=
  (r.1.getD backup,c.1)

private def readEntry (r : Option (OneBoard.Row k R) × Bool)
    (c : OneBoard.Col k m × Bool) (x : ℚ) : ℚ :=
  bit (match r.1 with | none => .zero | some _ => PhysicalTree.signedQ x) r.2 c.2

private theorem read_signed (e : Entry) : PhysicalTree.signedQ e.pay = e := by
  cases e <;> decide

def batchCode (backup : OneBoard.Row k R)
    (rp : Fin n → Option (OneBoard.Row k R) × Bool) (cp : Fin n → OneBoard.Col k m × Bool) :
    BatchCode (Fin n × Fin n) ℚ (CoreCell k R m) ℚ where
  send qs := qs.map (fun p => probe backup (rp p.1) (cp p.2))
  read qs ans := qs.zipWith (fun p z => (p,readEntry (rp p.1) (cp p.2) z.2)) ans

private theorem read_probe (backup : OneBoard.Row k R)
    (slot : Fin (2*(k+2)) → Fin R) (s : WordFamily.Word (k+1) m) (b : Bool)
    (r : Option (OneBoard.Row k R) × Bool) (c : OneBoard.Col k m × Bool) :
    readEntry r c (coreOracle slot s b (probe backup r c)) =
      bit (extBoard slot s b r.1 c.1) r.2 c.2 := by
  rcases r with ⟨_ | v,p⟩
  · rfl
  · change bit (PhysicalTree.signedQ (OneBoard.board slot s b v c.1).pay) p c.2 =
      bit (OneBoard.board slot s b v c.1) p c.2
    rw [read_signed]

theorem batchCode_faithful (backup : OneBoard.Row k R)
    (rp : Fin n → Option (OneBoard.Row k R) × Bool) (cp : Fin n → OneBoard.Col k m × Bool)
    (slot : Fin (2*(k+2)) → Fin R) (s : WordFamily.Word (k+1) m) (b : Bool) :
    (batchCode backup rp cp).Faithful (fun q => matrix slot s b rp cp q.1 q.2)
      (coreOracle slot s b) := by
  intro qs
  induction qs with
  | nil => rfl
  | cons p qs ih =>
    change (p,readEntry (rp p.1) (cp p.2) (coreOracle slot s b (probe backup (rp p.1) (cp p.2)))) :: _ = _ :: _
    rw [read_probe]
    exact congrArg (List.cons _) ih

noncomputable def coreAsk (backup : OneBoard.Row k R)
    (rp : Fin n → Option (OneBoard.Row k R) × Bool) (cp : Fin n → OneBoard.Col k m × Bool)
    (ask : Rule (Fin n × Fin n) ℚ) : Rule (CoreCell k R m) ℚ :=
  (batchCode backup rp cp).compile (Dedup.normalized ask)

noncomputable def restore (backup : OneBoard.Row k R)
    (rp : Fin n → Option (OneBoard.Row k R) × Bool) (cp : Fin n → OneBoard.Col k m × Bool)
    (ask : Rule (Fin n × Fin n) ℚ) (rounds : ℕ) (h : Transcript (CoreCell k R m) ℚ) :
    Transcript (Fin n × Fin n) ℚ :=
  Dedup.decode ask rounds ((batchCode backup rp cp).replay (Dedup.normalized ask) h)

/-- For every tape, the public layout compiler reconstructs all real answers.
One logical entry is requested per distinct physical purchase, even on padding. -/
theorem transfer (backup : OneBoard.Row k R)
    (rp : Fin n → Option (OneBoard.Row k R) × Bool) (cp : Fin n → OneBoard.Col k m × Bool)
    (ask : Rule (Fin n × Fin n) ℚ) (rounds : ℕ) (slot : Fin (2*(k+2)) → Fin R)
    (s : WordFamily.Word (k+1) m) (b : Bool) :
    let logical := run (coreAsk backup rp cp ask) (fun _ => coreOracle slot s b) rounds
    let real := run ask (fun _ q => matrix slot s b rp cp q.1 q.2) rounds
    restore backup rp cp ask rounds logical = real ∧ queryCount logical = distinctQueries real := by
  let base := fun q : Fin n × Fin n => matrix slot s b rp cp q.1 q.2
  let code := batchCode backup rp cp
  have faithful : code.Faithful base (coreOracle slot s b) :=
    batchCode_faithful backup rp cp slot s b
  have same := code.exact_replay (Dedup.normalized ask) base _ faithful rounds
  have bill := code.exact_cost (Dedup.normalized ask) base _ faithful 1
    (fun qs => by simp [code,batchCode]) rounds
  have bill' : queryCount (run (coreAsk backup rp cp ask) (fun _ => coreOracle slot s b) rounds) =
      queryCount (run (Dedup.normalized ask) (fun _ => base) rounds) := by
    simpa only [one_mul,coreAsk,code] using bill
  exact ⟨(congrArg (Dedup.decode ask rounds) same).trans (Dedup.replay ask rounds base),
    bill'.trans (Dedup.exact_purchases ask rounds base)⟩

end Replay

end
end Endpoint14.OnePhysical
