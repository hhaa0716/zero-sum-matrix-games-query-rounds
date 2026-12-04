import Endpoint14.AddressBridge

/-! The one-positive-entry boards of Appendix I.14. A public column is a word
and a tag. Each first-mismatch level occupies one secret row. The final tags
either share a new row or occupy distinct new rows. -/
namespace Endpoint14.OneBoard

open Phase WordFamily HiddenPath

abbrev Row (k R : ℕ) := Fin (2*(k+2)) × Fin R
abbrev Col (k m : ℕ) := Column (k+1) m

def firstRows (k : ℕ) : Fin (k+2) ↪ Fin (2*(k+2)) where
  toFun i := ⟨i.val, by have := i.isLt; omega⟩
  inj' := fun _ _ h => Fin.ext (congrArg (fun z : Fin (2*(k+2)) => z.val) h)

def bucket {k m : ℕ} (s : Word (k+1) m) (b : Bool) (c : Col k m) :
    Fin (2*(k+2)) :=
  if b then wideLabel s c else firstRows k (narrowLabel s c)

noncomputable def board {k R m : ℕ} (slot : Fin (2*(k+2)) → Fin R)
    (s : Word (k+1) m) (b : Bool) : Row k R → Col k m → Entry :=
  if b then Fibers.board (bucketRows slot) (wideLabel s) else
    Fibers.board ((firstRows k).trans (bucketRows slot)) (narrowLabel s)

private theorem entry {k R m : ℕ} (slot : Fin (2*(k+2)) → Fin R)
    (s : Word (k+1) m) (b : Bool) (r : Row k R) (c : Col k m) :
    board slot s b r c =
      if (bucket s b c,slot (bucket s b c)) = r then .pos else .zero := by
  by_cases e : (bucket s b c,slot (bucket s b c)) = r
  · rw [if_pos e]
    cases b <;> apply if_pos <;> exact e
  · rw [if_neg e]
    cases b <;> apply if_neg <;> exact e

theorem board_single {k R m : ℕ} (slot : Fin (2*(k+2)) → Fin R)
    (s : Word (k+1) m) (b : Bool) (c : Col k m) :
    ∃ hit : Row k R, ∀ r, board slot s b r c = if r = hit then .pos else .zero := by
  refine ⟨(bucket s b c,slot (bucket s b c)),fun r => ?_⟩
  rw [entry]
  by_cases e : (bucket s b c,slot (bucket s b c)) = r
  · rw [if_pos e,if_pos e.symm]
  · rw [if_neg e,if_neg (Ne.symm e)]

theorem logical_value {k R m : ℕ} (hm : 2 ≤ m) (slot : Fin (2*(k+2)) → Fin R)
    (s : Word (k+1) m) (b : Bool) :
    HasValue (fun r c => (board slot s b r c).pay)
      (if b then 1/(2*((k+2:ℕ):ℚ)) else 1/((k+2:ℕ):ℚ)) := by
  cases b with
  | false =>
    simpa only [board,Bool.false_eq_true,if_false,Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat]
      using Fibers.value ((firstRows k).trans (bucketRows slot)) (narrowLabel s)
        (narrowLabel_surjective hm s)
  | true =>
    simpa only [board,if_true,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
      using Fibers.value (bucketRows slot) (wideLabel s) (wideLabel_surjective hm s)

theorem binary_values {k R m : ℕ} (hm : 2 ≤ m) (slot : Fin (2*(k+2)) → Fin R)
    (s : Word (k+1) m) :
    HasValue (binaryBoard (board slot s false)) ((1+1/((k+2:ℕ):ℚ))/2) ∧
    HasValue (binaryBoard (board slot s true)) ((1+1/(2*((k+2:ℕ):ℚ)))/2) ∧
      ((1+1/((k+2:ℕ):ℚ))/2) - ((1+1/(2*((k+2:ℕ):ℚ)))/2) =
        1/(4*((k+2:ℕ):ℚ)) :=
  WordFamily.values hm s ((firstRows k).trans (bucketRows slot)) (bucketRows slot)

/-- Truncating the selected bucket at the word length forgets the terminal
tag and recovers the exact common-prefix length in either board. -/
private theorem clipped {k m : ℕ} (s : Word (k+1) m) (b : Bool) (c : Col k m) :
    min (bucket s b c).val (k+1) = (narrowLabel s (c.1,0)).val := by
  cases b with
  | false =>
    change min (narrowLabel s c).val (k+1) = (narrowLabel s c).val
    exact min_eq_left (by have := (narrowLabel s c).isLt; omega)
  | true =>
    change min (wideLabel s c).val (k+1) = (narrowLabel s (c.1,0)).val
    by_cases same : c.1 = s
    · rw [show (wideLabel s c).val = k+1+c.2.val by simp [wideLabel,same]]
      rw [show (narrowLabel s (c.1,0)).val = k+1 by simp [narrowLabel,same]]
      omega
    · rw [show (wideLabel s c).val = (firstMismatch s c.1 same).val by simp [wideLabel,same]]
      rw [show (narrowLabel s (c.1,0)).val = (firstMismatch s c.1 same).val by
        simp [narrowLabel,same]]
      exact min_eq_left (firstMismatch s c.1 same).isLt.le

def testedLetter {k : ℕ} (j : Fin (2*(k+2))) : Fin (k+1) :=
  ⟨min (j.val-1) k, by omega⟩

theorem hidden_hit {k R m : ℕ} (slot : Fin (2*(k+2)) → Fin R)
    (s : Word (k+1) m) (b : Bool) (i : ℕ) (j : Fin (2*(k+2)))
    (u : Fin R) (c : Col k m) (hi : i < k+1) (hj : i < j.val)
    (nz : board slot s b (j,u) c ≠ .zero) :
    slot j = u ∧ c.1 (testedLetter j) = s (testedLetter j) ∧ i ≤ (testedLetter j).val := by
  rw [entry] at nz
  have hit : (bucket s b c,slot (bucket s b c)) = (j,u) := by
    by_contra h
    exact nz (if_neg h)
  have bj : bucket s b c = j := congrArg Prod.fst hit
  have su : slot j = u := by simpa only [← bj] using congrArg Prod.snd hit
  have len := clipped s b c
  rw [bj] at len
  have d : (testedLetter j).val = min (j.val-1) k := rfl
  exact ⟨su,AddressBridge.letter_before_length s c.1 (testedLetter j) (by omega),by omega⟩

/-- When the current level is below the terminal, the visible answer
depends only on its own slot and on letters up through this level. -/
theorem visible_agrees {k R m : ℕ} (slot slot' : Fin (2*(k+2)) → Fin R)
    (s s' : Word (k+1) m) (b b' : Bool) (j : Fin (2*(k+2)))
    (u : Fin R) (c : Col k m) (hj : j.val < k+1) (hs : slot j = slot' j)
    (seen : ∀ d : Fin (k+1), d.val ≤ j.val → s d = s' d) :
    board slot s b (j,u) c = board slot' s' b' (j,u) c := by
  let level : Fin (k+2) := ⟨j.val,by omega⟩
  have eqLen := AddressBridge.length_eq_iff_of_agree (w:=c.1) (j:=level) seen
  have nl : (narrowLabel s (c.1,0)).val = j.val ↔
      (narrowLabel s' (c.1,0)).val = j.val := by
    simpa only [Fin.ext_iff] using eqLen
  have idx : bucket s b c = j ↔ bucket s' b' c = j := by
    simp only [Fin.ext_iff]
    have ea := clipped s b c
    have eb := clipped s' b' c
    omega
  simp only [entry,Prod.mk.injEq]
  by_cases e : bucket s b c = j
  · rw [e,idx.mp e,hs]
  · simp [e,mt idx.mpr e]

end Endpoint14.OneBoard
