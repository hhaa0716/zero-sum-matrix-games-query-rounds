import SparseRun
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Prod

/-! Actual lines read by the sparse threshold solver, including the cost of
querying only cells missing from an existing cache. -/

namespace Paper01.Upper.SparseCost
open Finset Paper01.Upper.SparseRun
open scoped Classical

variable {n : ℕ}

theorem batch_card (p : Problem n n) (s : State n n) (ht : 0 < p.τ) :
    ((p.batch s).card : ℝ) ≤ 1/p.τ := by
  by_cases hk : (p.K s).Nonempty
  · have hy := (p.choice_spec s hk).1.1
    apply (le_div_iff₀ ht).2
    calc
      _ = ∑ j ∈ p.batch s, p.τ := by simp
      _ ≤ ∑ j ∈ p.batch s, p.choice s j := sum_le_sum fun j hj => (mem_filter.mp hj).2
      _ ≤ ∑ j, p.choice s j :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => hy.1 j
      _ = 1 := hy.2
  · have hno : ¬ ∃ y ∈ p.K s, ∀ z ∈ p.K s, Paper01.SparseMass.objective s.cols p.τ y ≤
          Paper01.SparseMass.objective s.cols p.τ z := by
      rintro ⟨y, hy, _⟩
      exact hk ⟨y, hy⟩
    have he : p.batch s = ∅ := by
      ext j
      simp [Problem.batch, Paper01.SparseMass.removed, Problem.choice, select, hno, ht.not_ge]
    rw [he]
    simp [ht.le]

theorem neighbors_card (p : Problem n n) (d : ℕ) (cols : Finset (Fin n))
    (deg : ∀ j, (univ.filter fun i => p.E i j ≠ 0).card ≤ d) :
    (p.neighbors cols).card ≤ cols.card * d := by
  let supp (j : Fin n) := univ.filter fun i => p.E i j ≠ 0
  have he : p.neighbors cols = cols.biUnion supp := by
    ext i
    simp [Problem.neighbors, supp]
  rw [he]
  exact card_biUnion_le_card_mul _ _ _ (fun j _ => deg j)

abbrev Cell (n : ℕ) := Fin n × Fin n

def columnCells (cols : Finset (Fin n)) : Finset (Cell n) := univ ×ˢ cols

def rowCells (rows : Finset (Fin n)) : Finset (Cell n) := rows ×ˢ univ

noncomputable def columns (p : Problem n n) (r : ℕ) :=
  columnCells (p.batch (p.run r))

noncomputable def newRows (p : Problem n n) (r : ℕ) :=
  rowCells (p.neighbors (p.batch (p.run r)) \ (p.run r).rows)

/-- The second batch may use the first batch's answers. -/
theorem neighbor_observable (p p' : Problem n n) (Q : Finset (Fin n))
    (same : ∀ i j, j ∈ Q → (p.E i j = 0 ↔ p'.E i j = 0)) :
    p.neighbors Q = p'.neighbors Q := by
  ext i
  simp only [Problem.neighbors, mem_filter, mem_univ, true_and]
  exact exists_congr fun j => and_congr_right fun hj => not_congr (same i j hj)

theorem round_cells (p : Problem n n) (d r : ℕ) (ht : 0 < p.τ)
    (deg : ∀ j, (univ.filter fun i => p.E i j ≠ 0).card ≤ d) :
    ((columns p r).card:ℝ) + (newRows p r).card ≤ (n:ℝ)*(1+d)/p.τ := by
  let Q := p.batch (p.run r)
  have hq : (Q.card:ℝ) ≤ 1/p.τ := batch_card _ _ ht
  have hn := (card_le_card (sdiff_subset (s := p.neighbors Q) (t := (p.run r).rows))).trans
    (neighbors_card p d Q deg)
  have hr : (((p.neighbors Q \ (p.run r).rows).card):ℝ) ≤ Q.card * (d:ℝ) := by
    exact_mod_cast hn
  have he : ((columns p r).card:ℝ) + (newRows p r).card =
      n * (Q.card:ℝ) + ((p.neighbors Q \ (p.run r).rows).card:ℝ) * n := by
    simp [columns, newRows, columnCells, rowCells, Q]
  rw [he]
  calc
    _ ≤ n*(Q.card:ℝ) + Q.card*d*n := by gcongr
    _ = ((n:ℝ)*(1+d)) * Q.card := by ring
    _ ≤ _ := by
      simpa [div_eq_mul_inv, one_mul] using
        mul_le_mul_of_nonneg_left hq (show 0 ≤ (n:ℝ)*(1+d) by positivity)

/-- Process a sequence of requested batches in order and count only the
cells not answered previously (even if the same cell occurs in two lines). -/
def newCost {ι : Type*} [DecidableEq ι] (seen : Finset ι) : List (Finset ι) → ℕ
  | [] => 0
  | req :: rest => (req \ seen).card + newCost (seen ∪ req) rest

def endCache {ι : Type*} [DecidableEq ι] (seen : Finset ι) : List (Finset ι) → Finset ι
  | [] => seen
  | req :: rest => endCache (seen ∪ req) rest

theorem cache_identity {ι : Type*} [DecidableEq ι] (seen : Finset ι) (qs : List (Finset ι)) :
    seen.card + newCost seen qs = (endCache seen qs).card := by
  induction qs generalizing seen with
  | nil => simp [newCost, endCache]
  | cons q qs ih =>
    have he : seen ∪ (q \ seen) = seen ∪ q := by ext; simp
    have hc : seen.card + (q \ seen).card = (seen ∪ q).card := by
      rw [← he, card_union_of_disjoint]
      exact disjoint_sdiff_self_right
    simp only [newCost, endCache]
    rw [← Nat.add_assoc, hc, ih]

theorem cache_le_raw {ι : Type*} [DecidableEq ι] (seen : Finset ι) (qs : List (Finset ι)) :
    newCost seen qs ≤ (qs.map card).sum := by
  induction qs generalizing seen with
  | nil => simp [newCost]
  | cons q qs ih =>
    simpa only [newCost, List.map_cons, List.sum_cons] using
      Nat.add_le_add (card_le_card (sdiff_subset (s := q) (t := seen))) (ih (seen ∪ q))

theorem cache_le_square (seen : Finset (Cell n)) (qs : List (Finset (Cell n))) :
    newCost seen qs ≤ n^2 := by
  have hi := cache_identity seen qs
  have hu := card_le_card (subset_univ (endCache seen qs))
  simp only [card_univ, Fintype.card_prod, Fintype.card_fin, ← sq] at hu
  omega

/-- Requested queries in true temporal order; later rounds may be empty. -/
noncomputable def requests (p : Problem n n) : ℕ → List (Finset (Cell n))
  | 0 => [rowCells (p.run 0).rows]
  | r+1 => requests p r ++ [columns p r, newRows p r]

theorem requests_length (p : Problem n n) (T : ℕ) :
    (requests p T).length = 1 + 2*T := by
  induction T with
  | zero => simp [requests]
  | succ T ih => simp [requests, ih]; omega

theorem raw_trial (p : Problem n n) (d M T : ℕ) (ht : 0 < p.τ)
    (deg : ∀ j, (univ.filter fun i => p.E i j ≠ 0).card ≤ d)
    (setup : (p.run 0).rows.card ≤ M) :
    (((requests p T).map card).sum:ℝ) ≤ n*(M:ℝ) + T*((n:ℝ)*(1+d)/p.τ) := by
  induction T with
  | zero =>
    have he : ((((requests p 0).map card).sum):ℝ) = (p.run 0).rows.card * (n:ℝ) := by
      simp [requests, rowCells]
    rw [he]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    calc
      _ ≤ (M:ℝ)*n := by gcongr
      _ = _ := mul_comm ..
  | succ T ih =>
    simp only [requests, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero, Nat.cast_add, Nat.cast_succ]
    linarith only [ih, round_cells p d T ht deg]

theorem trial (p : Problem n n) (d M T : ℕ) (ht : 0 < p.τ)
    (deg : ∀ j, (univ.filter fun i => p.E i j ≠ 0).card ≤ d)
    (setup : (p.run 0).rows.card ≤ M) (seen : Finset (Cell n)) :
    (requests p T).length = 1 + 2*T ∧
    ((newCost seen (requests p T)):ℝ) ≤ min (n^2:ℝ)
      (n*(M:ℝ) + T*((n:ℝ)*(1+d)/p.τ)) := by
  refine ⟨requests_length .., le_min ?_ ?_⟩
  · exact_mod_cast cache_le_square seen (requests p T)
  · exact (show ((newCost seen (requests p T)):ℝ) ≤ ((requests p T).map card).sum
      by exact_mod_cast cache_le_raw seen (requests p T)).trans (raw_trial p d M T ht deg setup)

#print axioms trial
#print axioms neighbor_observable
end Paper01.Upper.SparseCost
