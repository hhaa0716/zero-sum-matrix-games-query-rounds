import SparseAlgorithm
import SparseBaseline

/-! The sparse threshold decision takes only the original rational matrix,
degree bound and precision. The witness of an unknown decomposition appears
exclusively in the proof. -/
namespace Paper01.Upper.SparseInput

open Finset
open scoped Classical
open SparseRun
variable {n : ℕ}

/-- Choose the prescribed number of full lines without using matrix entries. -/
noncomputable def lines (n k : ℕ) : Finset (Fin n) :=
  if h : ∃ S : Finset (Fin n), S.card = k then Classical.choose h else univ

theorem lines_card {k : ℕ} (hk : k ≤ n) : (lines n k).card = k := by
  obtain ⟨S,_,hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (by simpa using hk)
  have h : ∃ W : Finset (Fin n), W.card = k := ⟨S,hS⟩
  simpa only [lines, dif_pos h] using Classical.choose_spec h

noncomputable def ref [Nonempty (Fin n)] : Fin n := Classical.choice inferInstance

noncomputable def rows (n d : ℕ) := lines n (2*d+1)
noncomputable def cols (n d : ℕ) := lines n (4*d+1)

noncomputable def b [Nonempty (Fin n)] (A : Baseline.Matrix n) (d : ℕ) (i : Fin n) : ℝ :=
  Baseline.rowBase A (cols n d) ref i

noncomputable def c [Nonempty (Fin n)] (A : Baseline.Matrix n) (d : ℕ) (j : Fin n) : ℝ :=
  Baseline.colBase A (rows n d) (cols n d) ref j

noncomputable def E [Nonempty (Fin n)] (A : Baseline.Matrix n) (d : ℕ) (i j : Fin n) : ℝ :=
  (A i j : ℝ) - (b A d i + c A d j)

theorem decoded_entry [Nonempty (Fin n)] (A : Baseline.Matrix n) (d : ℕ) (i j : Fin n) :
    b A d i + c A d j + E A d i j = (A i j : ℝ) := by unfold E; ring

theorem decoded_local [Nonempty (Fin n)] {A A' : Baseline.Matrix n} (d : ℕ)
    (agree : ∀ i j, i ∈ rows n d ∨ j ∈ cols n d → A i j = A' i j) :
    b A d = b A' d ∧ c A d = c A' d := by
  obtain ⟨row,col⟩ := Baseline.local_reads _ _ ref agree
  exact ⟨funext (fun i => congrArg Rat.cast (row i)), funext (fun j => congrArg Rat.cast (col j))⟩

/-- Decode real residual bounds from the hidden rational promise in dimensions
where baselines are needed. The actual output functions never inspect s. -/
theorem decoded_facts [Nonempty (Fin n)] (A : Baseline.Matrix n) (d : ℕ)
    (s : Baseline.Sparse A d) (hn : 4*d+1 ≤ n) :
    (∀ i j, |E A d i j| ≤ 2) ∧
    (∀ i, (SparsePayoff.support (E A d i)).card ≤ d) ∧
    (∀ j, (univ.filter (fun i => E A d i j ≠ 0)).card ≤ d) := by
  classical
  have hrow : 2*d < (rows n d).card := by rw [rows, lines_card (by omega)]; omega
  have hcol : 4*d < (cols n d).card := by rw [cols, lines_card hn]; omega
  have h := (Baseline.recover s (rows n d) (cols n d) hrow hcol ref).2
  have eq (i j : Fin n) : E A d i j = (s.E i j : ℝ) := by
    simpa only [E,b,c,Rat.cast_sub,Rat.cast_add] using congrArg (fun z : ℚ => (z:ℝ)) (h i j)
  constructor
  · intro i j
    rw [eq]
    exact_mod_cast (Baseline.amplitude s (by omega) i j).2.2
  constructor
  · intro i
    simpa [SparsePayoff.support, eq] using s.row_degree i
  · intro j
    simpa [eq] using s.col_degree j

/-- When even the fixed baseline lines do not fit, read the full board. -/
noncomputable def stage [Nonempty (Fin n)] (A : Baseline.Matrix n) (d : ℕ) (v ε : ℝ) :=
  if 4*d+1 ≤ n then sparseStage (b A d) (c A d) (E A d) v ε d
  else fullTest (fun i j => (A i j : ℝ)) v

/-- With insufficient dimension the general sparse procedure already falls
back to the whole matrix, and any decoded residual recombines to that same matrix. -/
theorem stage_eq [Nonempty (Fin n)] (A : Baseline.Matrix n) (d : ℕ) (v ε : ℝ) :
    stage A d v ε = sparseStage (b A d) (c A d) (E A d) v ε d := by
  by_cases fits : 4*d+1 ≤ n
  · simp only [stage, if_pos fits]
  · simp only [stage, sparseStage, fits, false_and, if_false, decoded_entry]

theorem baseline_cost (d : ℕ) (fits : 4*d+1 ≤ n) :
    ((univ ×ˢ cols n d) ∪ (rows n d ×ˢ univ)).card ≤ n*(6*d+2) :=
  Baseline.query_batch_cost _ _ (lines_card (by omega)) (lines_card fits)
theorem stage_correct [Nonempty (Fin n)] (A : Baseline.Matrix n) (d : ℕ)
    (s : Baseline.Sparse A d) (hd : 0 < d) (v ε : ℝ) (hε : 0 < ε) :
    correct (fun i j => (A i j : ℝ)) v ε (stage A d v ε) := by
  unfold stage
  split
  next fits =>
    obtain ⟨amp,rd,cd⟩ := decoded_facts A d s fits
    have h := sparseStage_correct (b A d) (c A d) (E A d) v ε d hd hε amp rd cd
    simpa only [decoded_entry] using h
  next _ => exact fullTest_correct _ _ _ hε.le

#print axioms stage_correct
end Paper01.Upper.SparseInput


