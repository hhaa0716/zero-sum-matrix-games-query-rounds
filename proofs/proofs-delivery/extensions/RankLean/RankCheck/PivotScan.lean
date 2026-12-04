import RankCheck.Pivot

/-! A certificate scan can select a fresh pivot using only the paid scan
and the previously retained lines, even if unseen entries are filled
arbitrarily. -/
namespace RankCheck.Pivot

open Matrix

variable {F U V P : Type*} [Field F] [Fintype P] [DecidableEq P]

noncomputable def disagreements (K : Matrix U V F) (scan : Finset (U × V))
    (ans : U × V → F) : Finset (U × V) :=
  open Classical in scan.filter (fun a => ans a ≠ K a.1 a.2)

theorem disagreements_invariant {A B : Matrix U V F} (rows : P → U) (cols : P → V)
    (hr : ∀ p j, A (rows p) j = B (rows p) j)
    (hc : ∀ i p, A i (cols p) = B i (cols p))
    (scan : Finset (U × V)) {answers other : U × V → F}
    (hscan : ∀ a ∈ scan, answers a = other a) :
    disagreements (prediction A rows cols) scan answers =
      disagreements (prediction B rows cols) scan other := by
  classical
  rw [prediction_observable rows cols hr hc]
  ext a
  simp only [disagreements, Finset.mem_filter]
  by_cases ha : a ∈ scan
  · rw [hscan a ha]
  · simp [ha]

/-- If the scan returns a discrepancy, enlarging the stored minor at
this address is sound for every true matrix consistent with that scan. -/
theorem disagreement_grows {A B : Matrix U V F} (rows : P → U) (cols : P → V)
    (hw : (A.submatrix rows cols).det ≠ 0)
    (hr : ∀ p j, A (rows p) j = B (rows p) j)
    (hc : ∀ i p, A i (cols p) = B i (cols p))
    (scan : Finset (U × V)) (answers : U × V → F)
    (hscan : ∀ a ∈ scan, answers a = A a.1 a.2) {a : U × V}
    (ha : a ∈ disagreements (prediction B rows cols) scan answers) :
    (A.submatrix (appendLabel rows a.1) (appendLabel cols a.2)).det ≠ 0 := by
  classical
  obtain ⟨hs, hd⟩ := Finset.mem_filter.mp ha
  have he := prediction_observable rows cols hr hc
  apply witness_grows_minor _ _ _ hw
  rw [he, ← hscan a hs]
  exact hd

/-- Insert the entries paid in the second batch of a successful pivot. -/
noncomputable def insertCross (old : Matrix U V F) (a : U × V) (ans : U × V → F) :
    Matrix U V F :=
  open Classical in fun i j => if i = a.1 ∨ j = a.2 then ans (i,j) else old i j

omit [Field F] [Fintype P] [DecidableEq P] in
/-- The updated transcript is sufficient on the entire enlarged cross, even
at intersections of an old line with a newly scanned one. -/
theorem insertCross_reads {A B : Matrix U V F} (rows : P → U) (cols : P → V)
    (hr : ∀ p j, B (rows p) j = A (rows p) j)
    (hc : ∀ i p, B i (cols p) = A i (cols p))
    (a : U × V) (ans : U × V → F)
    (read : ∀ i j, (i = a.1 ∨ j = a.2) → ans (i,j) = A i j) :
    (∀ p j, insertCross B a ans (appendLabel rows a.1 p) j = A (appendLabel rows a.1 p) j) ∧
    (∀ i p, insertCross B a ans i (appendLabel cols a.2 p) = A i (appendLabel cols a.2 p)) := by
  classical
  constructor
  · rintro (p | ⟨⟩) j
    · change (if rows p = a.1 ∨ j = a.2 then _ else _) = _
      split_ifs with h
      · exact read _ _ h
      · exact hr _ _
    · exact (if_pos (Or.inl rfl)).trans (read _ _ (Or.inl rfl))
  · rintro i (p | ⟨⟩)
    · change (if i = a.1 ∨ cols p = a.2 then _ else _) = _
      split_ifs with h
      · exact read _ _ h
      · exact hc _ _
    · exact (if_pos (Or.inr rfl)).trans (read _ _ (Or.inr rfl))

end RankCheck.Pivot
