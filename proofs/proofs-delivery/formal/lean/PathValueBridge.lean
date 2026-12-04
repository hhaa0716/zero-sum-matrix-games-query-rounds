import PathTranscript
import Relabel

/-! Identify the actual §8 edge-sum input oracle with the matrix for which
the exact saddle certificates were proved, for arbitrary labels. -/

namespace Paper01.Path

open HiddenPath HiddenPathRelabel

private def rowIndex {m : ℕ} : Row m → Option ℕ
  | .inl _ => some 0
  | .inr (.inl i) => some (i.val + 1)
  | .inr (.inr (.inl _)) => some (m + 1)
  | .inr (.inr (.inr _)) => none

/-- Convert a path vertex in its order to the row type of the saddle proof. -/
def rowAt {m : ℕ} (i : Fin (m+2)) : Row m :=
  if h₀ : i.val = 0 then first else if h₁ : i.val = m+1 then last
  else middle ⟨i.val-1, by have := i.isLt; omega⟩

private theorem rowIndex_at {m : ℕ} (i : Fin (m+2)) :
    rowIndex (rowAt i) = some i.val := by
  unfold rowAt; split_ifs <;> simp_all [rowIndex, first, last, middle]
  omega

private theorem rowIndex_injective (m : ℕ) : Function.Injective (@rowIndex m) := by
  rintro (⟨⟩ | (i | (⟨⟩ | ⟨⟩))) (⟨⟩ | (j | (⟨⟩ | ⟨⟩))) h <;>
    simp_all [rowIndex, Fin.ext_iff] <;> omega

private theorem eq_rowAt {m : ℕ} (r : Row m) (i : Fin (m+2)) :
    r = rowAt i ↔ rowIndex r = some i.val := by
  rw [← rowIndex_at i]
  exact (rowIndex_injective m).eq_iff.symm

private theorem rowAt_ne_ordinary {m : ℕ} (i : Fin (m+2)) : rowAt i ≠ ordinary := by
  intro he
  have h := rowIndex_at i
  simp [he, ordinary, rowIndex] at h

def labelsOf {m n : ℕ} (rr : Row m ↪ Fin n) (cc : Col m ↪ Fin n) :
    Labels (m+1) (Fin n) (Fin n) where
  row i := rr (rowAt i)
  col j := cc (.inl j)

/-- A single column pulse, after matching the queried column label. -/
private def edgeAt {m : ℕ} (b : Bool) (r : Row m) (j : Fin (m+1)) : ℚ :=
  (if (b = true ∨ j.val+1 < m+1) ∧ rowIndex r = some (j.val+1) then 1 else 0) -
  (if rowIndex r = some j.val then 1 else 0)

private theorem signed_marked {m : ℕ} (b : Bool) (r : Row m) (j : Fin (m+1)) :
    (if r = first then 1 / lengthQ m else 0) + edgeAt b r j =
    signed b m r (.inl j) := by
  rcases r with ⟨⟩ | (i | (⟨⟩ | ⟨⟩)) <;> cases b <;>
    simp [first, edgeAt, rowIndex, signed, mark] <;>
    try simp only [Fin.ext_iff, Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last]
  all_goals
    have hj := j.isLt
    split_ifs <;> first | rfl | (exfalso; omega) | ring

private theorem signed_ordinary {m : ℕ} (b : Bool) (r : Row m) :
    (if r = first then 1 / lengthQ m else 0) = signed b m r (.inr ()) := by
  rcases r with ⟨⟩ | (i | (⟨⟩ | ⟨⟩)) <;> cases b <;> simp [signed, mark, first]

/-- Pointwise agreement of two independently defined matrices: the transcript
oracle sums edges on the full labeled board; the saddle proof uses row types. -/
theorem oracle_eq_labeled {m n : ℕ} (b : Bool)
    (rr : Row m ↪ Fin n) (cc : Col m ↪ Fin n) (i j : Fin n) :
    oracle (labelsOf rr cc) b (i,j) = labeledMatrix b rr cc i j := by
  classical
  let r := decode ordinary rr i
  let c := decode (.inr ()) cc j
  have hu (v : Fin (m+2)) : i = rr (rowAt v) ↔ r = rowAt v := by
    rw [eq_comm]; exact (decode_eq_iff_of_ne rr (rowAt_ne_ordinary v) i).symm
  have hc (v : Fin (m+1)) : j = cc (.inl v) ↔ c = .inl v := by
    rw [eq_comm]; exact (decode_eq_iff_of_ne cc (by simp) j).symm
  have hfirst : i = rr (rowAt (0 : Fin (m+2))) ↔ r = first := by
    simpa [rowAt] using hu (0 : Fin (m+2))
  let term := fun v : Fin (m+1) =>
    (if 2*v.val+2 ≤ 2*(m+1) ∧ (b=true ∨ v.val+1 < m+1) ∧
       (i,j) = posCell (labelsOf rr cc) v then (1:ℚ) else 0) -
    (if 2*v.val+1 ≤ 2*(m+1) ∧ (i,j) = negCell (labelsOf rr cc) v then (1:ℚ) else 0)
  have hterm (v : Fin (m+1)) : term v = if c = .inl v then edgeAt b r v else 0 := by
    have hv := v.isLt
    have h1 : 2*v.val+2 ≤ 2*(m+1) := by omega
    have h2 : 2*v.val+1 ≤ 2*(m+1) := by omega
    simp only [term, posCell, negCell, labelsOf, Prod.mk.injEq, hu, hc,
      eq_rowAt, Fin.val_succ, Fin.val_castSucc, h1, h2, true_and]
    by_cases he : c = .inl v <;> simp [he, edgeAt]
  change (1 + (if i = rr (rowAt (0 : Fin (m+2))) then (1:ℚ)/(m+1:ℕ) else 0) +
    ∑ v, term v) / 2 = (1 + signed b m r c) / 2
  have hsum : (∑ v, term v) = ∑ v, if c = .inl v then edgeAt b r v else 0 :=
    Finset.sum_congr rfl (fun v _ => hterm v)
  rw [hsum]
  have hlen : (↑(m+1 : ℕ) : ℚ) = lengthQ m := by simp [lengthQ]
  simp only [hfirst, hlen, add_assoc]
  rcases hcol : c with v | ⟨⟩
  · simp only [Sum.inl.injEq, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [signed_marked]
  · simp only [reduceCtorEq, if_false, Finset.sum_const_zero, add_zero]
    rw [signed_ordinary b r]

/-- For any injection of the k+1 marked rows plus an ordinary row and the k
marked columns plus an ordinary column into an arbitrary n×n board, the exact
values hold for the *same input oracle* given to the adaptive algorithm. -/
theorem oracle_exact_gap {m n : ℕ} (rr : Row m ↪ Fin n) (cc : Col m ↪ Fin n) :
    HasValue (fun i j => oracle (labelsOf rr cc) false (i,j)) (1/2) ∧
    HasValue (fun i j => oracle (labelsOf rr cc) true (i,j)) ((1 + step m)/2) ∧
    (1 + step m)/2 - 1/2 = 1 / (2 * lengthQ m * (lengthQ m + 1)) := by
  simpa only [oracle_eq_labeled] using labeled_exact_gap rr cc

private def rowNumber {m : ℕ} : Row m → Option (Fin (m+2))
  | .inl _ => some 0
  | .inr (.inl i) => some i.castSucc.succ
  | .inr (.inr (.inl _)) => some (Fin.last _)
  | .inr (.inr (.inr _)) => none

private theorem rowNumber_val {m : ℕ} (r : Row m) :
    Option.map Fin.val (rowNumber r) = rowIndex r := by
  rcases r with ⟨⟩ | (i | (⟨⟩ | ⟨⟩)) <;> rfl

private theorem rowNumber_inj (m : ℕ) : Function.Injective (@rowNumber m) := by
  intro r s h
  apply rowIndex_injective
  rw [← rowNumber_val, ← rowNumber_val, h]

private theorem rowNumber_at {m : ℕ} (i : Fin (m+2)) : rowNumber (rowAt i) = some i := by
  have h := (rowNumber_val (rowAt i)).trans (rowIndex_at i)
  cases he : rowNumber (rowAt i) with
  | none => simp [he] at h
  | some j => simp [he] at h; exact congrArg some (Fin.ext h)

private def spare {X Y : Type} (f : X → Y) (o : Y) : Option X → Y
  | none => o
  | some i => f i

private theorem spare_inj {X Y : Type} {f : X → Y} (hf : Function.Injective f)
    {o : Y} (ho : ∀ i, f i ≠ o) : Function.Injective (spare f o) := by
  intro a b h
  cases a with
  | none => cases b with
            | none => rfl
            | some i => exact (ho i h.symm).elim
  | some i => cases b with
              | none => exact (ho i h).elim
              | some j => exact congrArg some (hf h)

theorem exists_reps_of_placements {m n : ℕ} (L : Labels (m+1) (Fin n) (Fin n))
    (hr : Function.Injective L.row) (hc : Function.Injective L.col)
    (ro co : Fin n) (hro : ∀ i, L.row i ≠ ro) (hco : ∀ j, L.col j ≠ co) :
    ∃ (rr : Row m ↪ Fin n) (cc : Col m ↪ Fin n), labelsOf rr cc = L := by
  let rr : Row m ↪ Fin n := ⟨spare L.row ro ∘ rowNumber, (spare_inj hr hro).comp (rowNumber_inj m)⟩
  let cc : Col m ↪ Fin n := ⟨Sum.elim L.col (fun _ => co), by
    rintro (i | ⟨⟩) (j | ⟨⟩) h
    · exact congrArg Sum.inl (hc h)
    · exact (hco i h).elim
    · exact (hco j h.symm).elim
    · rfl⟩
  have equality : labelsOf rr cc = L := by
    have h1 : (labelsOf rr cc).row = L.row := by
      funext i; change spare L.row ro (rowNumber (rowAt i)) = L.row i
      rw [rowNumber_at]; rfl
    have h2 : (labelsOf rr cc).col = L.col := rfl
    cases L
    exact congrArg₂ Labels.mk h1 h2
  exact ⟨rr, cc, equality⟩

@[simp] theorem rowAt_last (m : ℕ) : rowAt (Fin.last (m+1)) = last := by
  simp [rowAt]

/-- Direct version for an arbitrary placement of the hidden labels.
No relationship between the numerical labels on opposite sides is required. -/
theorem oracle_exact_of_placements {m n : ℕ} (L : Labels (m+1) (Fin n) (Fin n))
    (hr : Function.Injective L.row) (hc : Function.Injective L.col)
    (ro co : Fin n) (hro : ∀ i, L.row i ≠ ro) (hco : ∀ j, L.col j ≠ co) :
    HasValue (fun i j => oracle L false (i,j)) (1/2) ∧
    HasValue (fun i j => oracle L true (i,j)) ((1 + step m)/2) ∧
    (1 + step m)/2 - 1/2 = 1 / (2 * lengthQ m * (lengthQ m + 1)) := by
  obtain ⟨rr, cc, he⟩ := exists_reps_of_placements L hr hc ro co hro hco
  simpa only [he] using oracle_exact_gap rr cc

/-- The two separating inputs are legal [0,1] rational-payoff matrices. -/
theorem oracle_entry_mem {m n : ℕ} (L : Labels (m+1) (Fin n) (Fin n))
    (hr : Function.Injective L.row) (hc : Function.Injective L.col)
    (ro co : Fin n) (hro : ∀ i, L.row i ≠ ro) (hco : ∀ j, L.col j ≠ co)
    (b : Bool) (i j : Fin n) :
    oracle L b (i,j) ∈ Set.Icc (0:ℚ) 1 := by
  obtain ⟨rr, cc, rfl⟩ := exists_reps_of_placements L hr hc ro co hro hco
  rw [oracle_eq_labeled]
  exact matrix_mem_unit b m _ _

/-- A row-only baseline is a special case of the paper's row-plus-column
baseline with all column baselines zero. Unmentioned rows and columns
may be duplicated any number of times. -/
def RowBaselineDegreeTwo {I J : Type} (A : I → J → ℚ) : Prop :=
  ∃ base : I → ℚ,
    (∀ i, ∃ S : Finset J, S.card ≤ 2 ∧ ∀ j ∉ S, A i j = base i) ∧
    (∀ j, ∃ S : Finset I, S.card ≤ 2 ∧ ∀ i ∉ S, A i j = base i)

private theorem decode_outside {D F : Type} {o : D} (rep : D ↪ F)
    {S : Finset D} (ho : o ∉ S) (l : F) (hl : l ∉ S.map rep) :
    decode o rep l ∉ S := by
  classical
  intro hs
  have hn : decode o rep l ≠ o := fun eq => ho (eq ▸ hs)
  have h := (decode_eq_iff_of_ne rep hn l).mp rfl
  exact hl (Finset.mem_map.mpr ⟨_, hs, h⟩)

private theorem noOrdCol {m : ℕ} (r : Row m) :
    (Sum.inr () : Col m) ∉ rowSupport m r := by
  rcases r with ⟨⟩ | (i | (⟨⟩ | ⟨⟩)) <;> simp [rowSupport]

private theorem noOrdRow {m : ℕ} (c : Col m) : ordinary ∉ colSupport m c := by
  cases c with
  | inr u => simp [colSupport]
  | inl j =>
    have hT : ordinary ≠ edgeTail j :=
      Fin.cases (by simp [edgeTail, ordinary, first])
        (fun i => by simp [edgeTail, ordinary, middle]) j
    have hH : ordinary ≠ edgeHead j :=
      Fin.lastCases (by simp [edgeHead, ordinary, last])
        (fun i => by simp [edgeHead, ordinary, middle]) j
    simp [colSupport,hT,hH]

theorem oracle_degree_two {m n : ℕ} (b : Bool) (rr : Row m ↪ Fin n) (cc : Col m ↪ Fin n) :
    RowBaselineDegreeTwo (fun i j => oracle (labelsOf rr cc) b (i,j)) := by
  classical
  let R := decode ordinary rr
  let C := decode (.inr ()) cc
  refine ⟨fun i => (1 + baseline m (R i)) / 2, ?_, ?_⟩
  · intro i
    refine ⟨(rowSupport m (R i)).map cc, by simpa using rowSupport_card m (R i), ?_⟩
    intro j hj
    have hs := decode_outside cc (noOrdCol (R i)) j hj
    change oracle (labelsOf rr cc) b (i,j) = _
    rw [oracle_eq_labeled]
    exact congrArg (fun t : ℚ => (1+t)/2) (outside_rowSupport b m (R i) (C j) hs)
  · intro j
    refine ⟨(colSupport m (C j)).map rr, by simpa using colSupport_card m (C j), ?_⟩
    intro i hi
    have hs := decode_outside rr (noOrdRow (C j)) i hi
    change oracle (labelsOf rr cc) b (i,j) = _
    rw [oracle_eq_labeled]
    exact congrArg (fun t : ℚ => (1+t)/2) (outside_colSupport b m (R i) (C j) hs)

#print axioms oracle_exact_gap
#print axioms oracle_exact_of_placements
#print axioms oracle_entry_mem
#print axioms oracle_degree_two
end Paper01.Path
