import CrossRun
import CrossCells

/-! Local information sufficient for each of the two batches of a phase. -/
namespace BinaryReduction.CrossLocal

open Finset Paper01.Upper.IntervalSolver Paper01.SamplingNet Paper01.Upper.ZeroError
open BinaryReduction.CrossRun BinaryReduction.CrossCompress BinaryReduction.CrossHistory
open scoped Classical
noncomputable section

variable {n k : ℕ} [NeZero n] {δ : ℝ}

def rect (S : Sides n) := S.rows ×ˢ S.cols

def scan (p : Tuple n k) := CrossCells.cross (univ.image p.a) (univ.image p.b)

def Agree (A B : Board n) (F : Finset (Fin n × Fin n)) : Prop :=
  ∀ q ∈ F, A q.1 q.2 = B q.1 q.2

private def restrictedChoice (S : Sides n) (hn : S.rows.Nonempty ∧ S.cols.Nonempty)
    (D : S.rows → S.cols → ℝ) (good : ∀ i j, D i j ∈ Set.Icc 0 1)
    (hδ : 0 < δ) : Tuple n (supportSize n δ) := by
  letI : Nonempty S.rows := hn.1.to_subtype
  letI : Nonempty S.cols := hn.2.to_subtype
  let h := restricted_witnesses D good (by simpa using S.rows.card_le_univ)
    (by simpa using S.cols.card_le_univ) hδ (n := n)
  exact ⟨fun t => (h.choose t).val, fun t => (h.choose_spec.choose t).val, gameValue D⟩

private theorem pick_restricted (A : Board n) (hA : ∀ i j, A i j ∈ Set.Icc 0 1)
    (hδ : 0 < δ) (S : Sides n) (hn : S.rows.Nonempty ∧ S.cols.Nonempty) :
    pick A hA hδ S =
      restrictedChoice S hn (fun i j => A i j) (fun i j => hA i j) hδ := by
  rw [pick, dif_pos hn]
  rfl

variable {A B : Board n}

/-- Choosing an equilibrium value and empirical witnesses reads only the
specified rectangle. This also covers the empty-rectangle default. -/
theorem pick_eq (hA : ∀ i j, A i j ∈ Set.Icc 0 1) (hB : ∀ i j, B i j ∈ Set.Icc 0 1)
    (hδ : 0 < δ) (S : Sides n) (hr : Agree A B (rect S)) :
    pick A hA hδ S = pick B hB hδ S := by
  by_cases hn : S.rows.Nonempty ∧ S.cols.Nonempty
  · rw [pick_restricted A hA hδ S hn, pick_restricted B hB hδ S hn]
    have he : (fun (i : S.rows) (j : S.cols) => A i j) =
        (fun (i : S.rows) (j : S.cols) => B i j) := by
      funext i j
      exact hr (i.val,j.val) (Finset.mem_product.mpr ⟨i.property,j.property⟩)
    congr 1
  · simp [pick, hn]

theorem select_eq (hA : ∀ i j, A i j ∈ Set.Icc 0 1) (hB : ∀ i j, B i j ∈ Set.Icc 0 1)
    (hδ : 0 < δ) (S : Sides n) (t : ℕ) (hr : Agree A B (rect S)) :
    select A hA hδ t S = select B hB hδ t S := by
  simp only [select, pick_eq hA hB hδ S hr]

omit [NeZero n] in
private theorem on_rows (p : Tuple n k) (hs : Agree A B (scan p))
    (t : Fin k) (j : Fin n) : A (p.a t) j = B (p.a t) j :=
  hs (p.a t,j) (mem_union_left _ (mem_product.mpr ⟨mem_image_of_mem p.a (mem_univ t), mem_univ j⟩))

omit [NeZero n] in
private theorem on_cols (p : Tuple n k) (hs : Agree A B (scan p))
    (i : Fin n) (t : Fin k) : A i (p.b t) = B i (p.b t) :=
  hs (i,p.b t) (mem_union_right _ (mem_product.mpr ⟨mem_univ i,mem_image_of_mem p.b (mem_univ t)⟩))

/-- Once the witnesses are chosen, their complete lines determine all the
sets of violating actions at this phase. -/
theorem marks_eq (hA : ∀ i j, A i j ∈ Set.Icc 0 1) (hB : ∀ i j, B i j ∈ Set.Icc 0 1)
    (hδ : 0 < δ) (S : Sides n) (t : ℕ) (hr : Agree A B (rect S))
    (hs : Agree A B (scan (pick A hA hδ S))) :
    badRows A δ (select A hA hδ t S) = badRows B δ (select B hB hδ t S) ∧
    badCols A δ (select A hA hδ t S) = badCols B δ (select B hB hδ t S) := by
  let p := pick A hA hδ S
  have row (i : Fin n) : empirical (A i) p.b = empirical (B i) p.b := by
    unfold empirical
    simp only [on_cols p hs i]
  have col (j : Fin n) :
      empirical (fun i => A i j) p.a = empirical (fun i => B i j) p.a := by
    unfold empirical
    simp only [on_rows p hs]
  rw [← select_eq hA hB hδ S t hr]
  constructor
  · ext i
    simp only [badRows, mem_filter, mem_univ, true_and, select, empirical_mean]
    exact (row i) ▸ Iff.rfl
  · ext j
    simp only [badCols, mem_filter, mem_univ, true_and, select, empirical_mean]
    exact (col j) ▸ Iff.rfl

theorem extend_eq (hA : ∀ i j, A i j ∈ Set.Icc 0 1) (hB : ∀ i j, B i j ∈ Set.Icc 0 1)
    (hδ : 0 < δ) (S : Sides n) (t : ℕ) (hr : Agree A B (rect S))
    (hs : Agree A B (scan (pick A hA hδ S))) :
    extend A δ S (select A hA hδ t S) = extend B δ S (select B hB hδ t S) := by
  obtain ⟨rows,cols⟩ := marks_eq hA hB hδ S t hr hs
  simp only [extend, rows, cols]

#print axioms pick_eq
#print axioms extend_eq
end
end BinaryReduction.CrossLocal
