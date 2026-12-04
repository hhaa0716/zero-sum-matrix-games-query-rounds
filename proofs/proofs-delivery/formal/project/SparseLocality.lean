import SparseRun

/-! Information available to a sparse threshold round. The column batch is
computed from the public baselines and the answers on rows already read.
Only after the answers on those columns arrive are the neighboring rows
selected. -/

namespace Paper01.Upper.SparseRun
open Finset
open scoped Classical
variable {m n : ℕ}

/-- Data known after the baseline reconstruction, with the current trial parameters. -/
structure Known (m n : ℕ) where
  b : Fin m → ℝ
  c : Fin n → ℝ
  cutoff : ℝ
  τ : ℝ
  v : ℝ

def Problem.known (p : Problem m n) : Known m n := ⟨p.b, p.c, p.cutoff, p.τ, p.v⟩

/-- The caller supplies entries on requested rows only. -/
abbrev RowAnswers (R : Finset (Fin m)) (n : ℕ) :=
  (i : Fin m) → i ∈ R → Fin n → ℝ

/-- The caller supplies entries on requested columns only. -/
abbrev ColAnswers (m : ℕ) (Q : Finset (Fin n)) :=
  (j : Fin n) → j ∈ Q → Fin m → ℝ

noncomputable def Known.fill (k : Known m n) (R : Finset (Fin m)) (a : RowAnswers R n) :
    Problem m n :=
  ⟨k.b, k.c,
    fun i j => if hi : i ∈ R then a i hi j - (k.b i + k.c j) else 0,
    k.cutoff, k.τ, k.v⟩

def Problem.rowAnswers (p : Problem m n) (R : Finset (Fin m)) : RowAnswers R n :=
  fun i _ j => p.aug (some i) j

def Problem.colAnswers (p : Problem m n) (Q : Finset (Fin n)) : ColAnswers m Q :=
  fun j _ i => p.aug (some i) j

/-- Concrete equality of the feasible sets of the full and observed boards. -/
theorem Problem.fill_K (p : Problem m n) (s : State m n) :
    (p.known.fill s.rows (p.rowAnswers s.rows)).K s = p.K s := by
  let f := p.known.fill s.rows (p.rowAnswers s.rows)
  have same (i : Option (Fin m)) (hi : active s.rows i) (j : Fin n) :
      f.aug i j = p.aug i j := by
    cases i with
    | none => rfl
    | some i =>
      change i ∈ s.rows at hi
      simp only [f, Known.fill, Problem.known, Problem.aug, Problem.rowAnswers, dif_pos hi]
      ring
  change Paper01.SparseMass.feasible f.aug p.v (active s.rows) = Paper01.SparseMass.feasible p.aug p.v (active s.rows)
  ext z
  constructor
  · rintro ⟨hz, h⟩
    refine ⟨hz, fun i hi => ?_⟩
    simpa only [Paper01.SparseMass.rowPayoff, same i hi] using h i hi
  · rintro ⟨hz, h⟩
    refine ⟨hz, fun i hi => ?_⟩
    simpa only [Paper01.SparseMass.rowPayoff, same i hi] using h i hi

theorem Problem.fill_choice (p : Problem m n) (s : State m n) :
    (p.known.fill s.rows (p.rowAnswers s.rows)).choice s = p.choice s := by
  dsimp only [Problem.choice]
  rw [p.fill_K s]
  rfl

/-- A column batch computed without access to any unread row. -/
noncomputable def Known.askCols (k : Known m n) (s : State m n)
    (a : RowAnswers s.rows n) := (k.fill s.rows a).batch s

theorem Problem.askCols_is_batch (p : Problem m n) (s : State m n) :
    p.known.askCols s (p.rowAnswers s.rows) = p.batch s := by
  unfold Known.askCols Problem.batch
  rw [p.fill_choice s]
  rfl

/-- After receiving the columns, their entries alone suffice to discover
the new rows. Baseline data were fixed before these columns were chosen. -/
noncomputable def Known.askRows (k : Known m n) (Q : Finset (Fin n))
    (a : ColAnswers m Q) : Finset (Fin m) :=
  univ.filter (fun i => ∃ j, ∃ hj : j ∈ Q, a j hj i ≠ k.b i + k.c j)

theorem Problem.askRows_is_neighbors (p : Problem m n) (Q : Finset (Fin n)) :
    p.known.askRows Q (p.colAnswers Q) = p.neighbors Q := by
  ext i
  simp only [Known.askRows, Problem.neighbors, Finset.mem_filter, Finset.mem_univ, true_and,
    Problem.known, Problem.colAnswers, Problem.aug, ne_eq, add_eq_left]
  constructor <;> rintro ⟨j, hj, he⟩ <;> exact ⟨j, hj, he⟩

/-- One full state update factors through first the read-row data and then
the answers to the particular column batch chosen from those data. -/
theorem Problem.advance_from_answers (p : Problem m n) (s : State m n) :
    let Q := p.known.askCols s (p.rowAnswers s.rows)
    p.advance s = ⟨s.rows ∪ p.known.askRows Q (p.colAnswers Q), s.cols \ Q⟩ := by
  dsimp only
  rw [p.askCols_is_batch, p.askRows_is_neighbors]
  rfl

#print axioms Problem.advance_from_answers
end Paper01.Upper.SparseRun
