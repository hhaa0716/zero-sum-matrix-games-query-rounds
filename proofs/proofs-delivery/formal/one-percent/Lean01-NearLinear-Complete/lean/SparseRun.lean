import SparseFeasible
import SparsePayoff

/-! Actual threshold-optimization run for the sparse algorithm of §§6–7.
Every chosen center is computed from the rows in the current restricted game.
The newly requested columns and their exceptional neighbors determine the next
state. An empty feasible region causes the decision to return a row certificate;
the arbitrary default center after that event is never used in a certificate. -/

namespace Paper01.Upper.SparseRun

open Finset
open scoped Classical
open Paper01


structure Problem (m n : ℕ) where
  b : Fin m → ℝ
  c : Fin n → ℝ
  E : Fin m → Fin n → ℝ
  cutoff : ℝ
  τ : ℝ
  v : ℝ

structure State (m n : ℕ) where
  rows : Finset (Fin m)
  cols : Finset (Fin n)

variable {m n : ℕ}

def Problem.aug (p : Problem m n) : Option (Fin m) → Fin n → ℝ
  | none, j => p.cutoff + p.c j
  | some i, j => p.b i + p.c j + p.E i j

def active (r : Finset (Fin m)) : Set (Option (Fin m))
  | none => True
  | some i => i ∈ r

def Problem.K (p : Problem m n) (s : State m n) :=
  SparseMass.feasible p.aug p.v (active s.rows)

/-- Canonical tie breaking is a function of the visible feasible set and objective. -/
noncomputable def select (K : Set (Fin n → ℝ)) (F : Finset (Fin n)) (τ : ℝ) : Fin n → ℝ :=
  if h : ∃ y ∈ K, ∀ z ∈ K, SparseMass.objective F τ y ≤ SparseMass.objective F τ z then
    Classical.choose h
  else 0

noncomputable def Problem.choice (p : Problem m n) (s : State m n) : Fin n → ℝ :=
  select (p.K s) s.cols p.τ

theorem Problem.choice_spec (p : Problem m n) (s : State m n) (hs : (p.K s).Nonempty) :
    p.choice s ∈ p.K s ∧
    ∀ z ∈ p.K s, SparseMass.objective s.cols p.τ (p.choice s) ≤ SparseMass.objective s.cols p.τ z := by
  have ⟨y, hy, hopt, _⟩ := SparseMass.exists_sparse_center p.aug p.v (active s.rows) s.cols p.τ hs
  have hit : ∃ y ∈ p.K s, ∀ z ∈ p.K s,
      SparseMass.objective s.cols p.τ y ≤ SparseMass.objective s.cols p.τ z := ⟨y, hy, hopt⟩
  simpa only [Problem.choice, select, dif_pos hit] using Classical.choose_spec hit
noncomputable def Problem.batch (p : Problem m n) (s : State m n) :=
  SparseMass.removed s.cols p.τ (p.choice s)

noncomputable def Problem.neighbors (p : Problem m n) (Q : Finset (Fin n)) :=
  univ.filter fun i => ∃ j ∈ Q, p.E i j ≠ 0

noncomputable def Problem.advance (p : Problem m n) (s : State m n) : State m n :=
  ⟨s.rows ∪ p.neighbors (p.batch s), s.cols \ p.batch s⟩

noncomputable def Problem.run (p : Problem m n) : ℕ → State m n
  | 0 => ⟨univ.filter (p.cutoff < p.b ·), univ⟩
  | r+1 => p.advance (p.run r)

noncomputable def Problem.y (p : Problem m n) (r : ℕ) := p.choice (p.run r)

theorem Problem.cols_remaining (p : Problem m n) (r : ℕ) :
    (p.run r).cols = SparseMass.remaining univ p.τ p.y r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change (p.run r).cols \ SparseMass.removed (p.run r).cols p.τ (p.y r) = _
    rw [ih]
    rfl

theorem Problem.cols_available (p : Problem m n) (r : ℕ) :
    (p.run r).cols = SparsePayoff.available p.τ p.y r := by
  induction r with
  | zero =>
    change univ = _
    ext j
    simp [SparsePayoff.available]
  | succ r ih =>
    rw [SparsePayoff.available_succ, ← ih]
    change (p.run r).cols \ SparseMass.removed (p.run r).cols p.τ (p.y r) = _
    ext j
    simp [SparseMass.removed]
    tauto

theorem Problem.batch_eq (p : Problem m n) (r : ℕ) :
    p.batch (p.run r) = SparsePayoff.batch p.τ p.y r := by
  change ((p.run r).cols).filter (fun j => p.τ ≤ p.y r j) = _
  rw [p.cols_available]
  rfl

theorem Problem.rows_read (p : Problem m n) (r : ℕ) (i : Fin m) :
    i ∈ (p.run r).rows ↔ SparsePayoff.Read (p.E i) (p.b i) p.cutoff p.τ p.y r := by
  induction r with
  | zero => simp [Problem.run, SparsePayoff.Read]
  | succ r ih =>
    change i ∈ (p.run r).rows ∪ p.neighbors (p.batch (p.run r)) ↔ _
    rw [Finset.mem_union, ih, p.batch_eq]
    simp only [Problem.neighbors, Finset.mem_filter, Finset.mem_univ, true_and, SparsePayoff.Read]
    constructor
    · rintro ((hb | ⟨u, hu, he⟩) | he)
      · exact Or.inl hb
      · exact Or.inr ⟨u, by omega, he⟩
      · exact Or.inr ⟨r, by omega, he⟩
    · rintro (hb | ⟨u, hu, he⟩)
      · exact Or.inl (Or.inl hb)
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hu) with h | rfl
        · exact Or.inl (Or.inr ⟨u, h, he⟩)
        · exact Or.inr he

theorem Problem.active_mono (p : Problem m n) : Monotone (fun r => active (p.run r).rows) := by
  apply monotone_nat_of_le_succ
  intro r i hi
  cases i with
  | none => trivial
  | some i => exact Finset.mem_union_left _ hi

/-- The real run's history at each step agrees with the sets used in the
payoff proof. Its feasibility gives all three local payoff hypotheses. -/
theorem Problem.run_constraints (p : Problem m n) (r : ℕ) (hs : (p.K (p.run r)).Nonempty) :
    p.y r ∈ stdSimplex ℝ (Fin n) ∧
    (∀ i, SparsePayoff.Read (p.E i) (p.b i) p.cutoff p.τ p.y r →
      ∑ j, p.y r j * (p.b i + p.c j + p.E i j) ≤ p.v) ∧
    ∑ j, p.y r j * (p.cutoff + p.c j) ≤ p.v := by
  have h := (p.choice_spec (p.run r) hs).1
  refine ⟨h.1, fun i hi => ?_, ?_⟩
  · have hh := h.2 (some i) ((p.rows_read r i).2 hi)
    simpa only [SparseMass.rowPayoff, Problem.aug, Problem.y, mul_comm] using hh
  · have hh := h.2 none trivial
    simpa only [SparseMass.rowPayoff, Problem.aug, Problem.y, mul_comm] using hh

/-- No mass-disjointness or final-comparator premises: they follow from
the update and the restricted LP minimizers chosen by this run. -/
theorem Problem.run_mass (p : Problem m n) (T : ℕ)
    (hs : ∀ r ≤ T, (p.K (p.run r)).Nonempty) :
    ∑ t : Fin (T+1), SparsePayoff.mass p.τ p.y t ≤ 1 := by
  have h := SparseMass.trace_charge_le_one p.aug p.v p.τ univ T
    (fun r => active (p.run r).rows) p.active_mono p.y
    (fun r hr => (p.choice_spec _ (hs r hr)).1)
    (fun r hr z hz => by
      rw [← p.cols_remaining r]
      exact (p.choice_spec _ (hs r hr)).2 z hz)
  have hterm (r : ℕ) : SparseMass.charge (SparseMass.remaining univ p.τ p.y r) p.τ (p.y r) = SparsePayoff.mass p.τ p.y r := by
    rw [← p.cols_remaining r, p.cols_available]
    rfl
  simpa only [hterm] using h

#print axioms Problem.run_mass
end Paper01.Upper.SparseRun

