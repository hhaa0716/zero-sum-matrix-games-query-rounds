import Endpoint14.Fibers

/-! A public dictionary for the one-positive-entry construction in I.14.
The columns are words with a public tag. Each mismatch level has a single
occupied row. At the secret word the tag is ignored by one board and
selects a distinct row on the other board. -/
namespace Endpoint14.WordFamily

open HiddenPath Phase Fibers

abbrev Word (L m : ℕ) := Fin L → Fin m
abbrev Column (L m : ℕ) := Word L m × Fin (L+2)

def mismatches {L m : ℕ} (s w : Word L m) : Finset (Fin L) :=
  Finset.univ.filter (fun i => w i ≠ s i)

private theorem exists_mismatch {L m : ℕ} {s w : Word L m} (h : w ≠ s) :
    (mismatches s w).Nonempty := by
  by_contra hn
  apply h
  funext i
  by_contra hi
  exact hn ⟨i, by simpa [mismatches] using hi⟩

def firstMismatch {L m : ℕ} (s w : Word L m) (h : w ≠ s) : Fin L :=
  (mismatches s w).min' (exists_mismatch h)

theorem firstMismatch_spec {L m : ℕ} (s w : Word L m) (h : w ≠ s) :
    w (firstMismatch s w h) ≠ s (firstMismatch s w h) ∧
    ∀ j < firstMismatch s w h, w j = s j := by
  have hmem := Finset.min'_mem (mismatches s w) (exists_mismatch h)
  refine ⟨(Finset.mem_filter.mp hmem).2, ?_⟩
  intro j hj
  by_contra hne
  have hjmem : j ∈ mismatches s w := by simpa [mismatches] using hne
  exact (not_le_of_gt hj) (Finset.min'_le _ _ hjmem)

def narrowLabel {L m : ℕ} (s : Word L m) (c : Column L m) : Fin (L+1) :=
  if h : c.1 = s then Fin.last L else (firstMismatch s c.1 h).castSucc

def wideLabel {L m : ℕ} (s : Word L m) (c : Column L m) : Fin (2*(L+1)) :=
  if h : c.1 = s then ⟨L+c.2.val, by have := c.2.isLt; omega⟩
  else ⟨(firstMismatch s c.1 h).val, by have := (firstMismatch s c.1 h).isLt; omega⟩

private theorem level_reachable {L m : ℕ} (hm : 2 ≤ m) (s : Word L m) (i : Fin L) :
    ∃ (w : Word L m) (h : w ≠ s), firstMismatch s w h = i := by
  let letter : Fin m := if (s i).val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have different : letter ≠ s i := by
    intro heq
    have hv := congrArg Fin.val heq
    by_cases hz : (s i).val = 0 <;> simp [letter, hz] at hv
    omega
  let w : Word L m := fun j => if j = i then letter else s j
  have h : w ≠ s := fun heq => different (by simpa [w] using congrFun heq i)
  refine ⟨w,h,?_⟩
  by_contra hn
  have hb := (firstMismatch_spec s w h).1
  simp [w, hn] at hb

theorem narrowLabel_surjective {L m : ℕ} (hm : 2 ≤ m) (s : Word L m) :
    Function.Surjective (narrowLabel s) := by
  intro k
  by_cases hk : k.val < L
  · obtain ⟨w,h,hi⟩ := level_reachable hm s ⟨k.val,hk⟩
    refine ⟨(w,0),?_⟩
    apply Fin.ext
    simp [narrowLabel, h, hi]
  · refine ⟨(s,0),?_⟩
    apply Fin.ext
    have := k.isLt
    simp [narrowLabel]
    omega

theorem wideLabel_surjective {L m : ℕ} (hm : 2 ≤ m) (s : Word L m) :
    Function.Surjective (wideLabel s) := by
  intro k
  by_cases hk : k.val < L
  · obtain ⟨w,h,hi⟩ := level_reachable hm s ⟨k.val,hk⟩
    refine ⟨(w,0),?_⟩
    apply Fin.ext
    simp [wideLabel, h, hi]
  · have := k.isLt
    let tag : Fin (L+2) := ⟨k.val-L, by omega⟩
    refine ⟨(s,tag),?_⟩
    apply Fin.ext
    simp [wideLabel, tag]
    omega

/-- An arbitrary choice of a slot from each disjoint public bucket is injective.
In particular the slots may be chosen independently for a hard distribution. -/
def bucketRows {k R : ℕ} (slot : Fin k → Fin R) : Fin k ↪ (Fin k × Fin R) where
  toFun i := (i,slot i)
  inj' := fun _ _ h => congrArg Prod.fst h

/-- Every allowed placement and every secret have these two saddle values
on the actual binary arrays. The first board uses L+1 rows and the second
uses 2(L+1). No frequency or balancing condition on column fibers is needed. -/
theorem values {L m : ℕ} {I : Type} [Fintype I] (hm : 2 ≤ m)
    (s : Word L m) (narrow : Fin (L+1) ↪ I) (wide : Fin (2*(L+1)) ↪ I) :
    HasValue (binaryBoard (board narrow (narrowLabel s))) ((1+1/((L+1:ℕ):ℚ))/2) ∧
    HasValue (binaryBoard (board wide (wideLabel s))) ((1+1/(2*((L+1:ℕ):ℚ)))/2) ∧
    ((1+1/((L+1:ℕ):ℚ))/2) - ((1+1/(2*((L+1:ℕ):ℚ)))/2) =
      1/(4*((L+1:ℕ):ℚ)) :=
  paired_values (L+1) (by omega) narrow wide (narrowLabel s) (wideLabel s)
    (narrowLabel_surjective hm s) (wideLabel_surjective hm s)

/-- With shared level rows, all word columns off the secret have identical
entries, including both physical phases of every row and column. -/
theorem agree_off_secret {L m : ℕ} {I : Type} (s : Word L m)
    (narrow : Fin (L+1) ↪ I) (wide : Fin (2*(L+1)) ↪ I)
    (shared : ∀ j : Fin L, narrow j.castSucc = wide ⟨j.val, by have := j.isLt; omega⟩)
    (c : Column L m) (hc : c.1 ≠ s) (row : I × Bool) (phase : Bool) :
    binaryBoard (board narrow (narrowLabel s)) row (c,phase) =
      binaryBoard (board wide (wideLabel s)) row (c,phase) := by
  have eqrow : narrow (narrowLabel s c) = wide (wideLabel s c) := by
    simpa [narrowLabel, wideLabel, hc] using shared (firstMismatch s c.1 hc)
  simp only [binaryBoard, board]
  rw [eqrow]

end Endpoint14.WordFamily
