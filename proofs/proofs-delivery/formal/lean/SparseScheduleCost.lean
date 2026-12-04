import SparseCost
import SparseSchedule

/-! Cost of the actual alternating row/column batch schedule. The raw count
also covers repeated row requests, so caching can only improve this bound. -/

namespace Paper01.Upper.SparseScheduleCost
open Finset Paper01.Upper.SparseRun Paper01.Upper.SparseCost

theorem paired_sum (f : ℕ → ℕ) (T : ℕ) :
    ∑ t ∈ range (2*T+1), f t = f 0 + ∑ r ∈ range T, (f (2*r+1) + f (2*r+2)) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [show 2*(T+1)+1 = (2*T+1+1)+1 by omega, sum_range_succ,
      sum_range_succ, ih, sum_range_succ]
    omega

/-- Exact number of ordered entry queries for one initial row batch and
T alternating pairs of full-column/incident-row batches on a rectangular
matrix. No assumption that consecutive row requests are distinct. -/
theorem alternating_count {m n : ℕ} (R : Finset (Fin m))
    (Q : ℕ → Finset (Fin n)) (N : ℕ → Finset (Fin m))
    (schedule : ℕ → List (Fin m × Fin n))
    (setup : (schedule 0).length = R.card * n)
    (column_batch : ∀ r, (schedule (2*r+1)).length = m * (Q r).card)
    (row_batch : ∀ r, (schedule (2*r+2)).length = (N r).card * n)
    (T : ℕ) : ∑ t ∈ range (2*T+1), (schedule t).length =
    R.card * n + ∑ r ∈ range T, (m * (Q r).card + (N r).card * n) := by
  rw [paired_sum, setup]
  simp only [column_batch, row_batch]

/-- Query accounting for the actual sparse neighbors, including previously
seen rows if requested again. -/
theorem raw_schedule_upper {n : ℕ} (p : Problem n n) (d M T : ℕ) (ht : 0 < p.τ)
    (degree : ∀ j, (univ.filter (fun i => p.E i j ≠ 0)).card ≤ d)
    (row_count : (p.run 0).rows.card ≤ M) (schedule : ℕ → List (Fin n × Fin n))
    (setup : (schedule 0).length = (p.run 0).rows.card * n)
    (col : ∀ r, (schedule (2*r+1)).length = n * (p.batch (p.run r)).card)
    (row : ∀ r, (schedule (2*r+2)).length =
      (p.neighbors (p.batch (p.run r))).card * n) :
    (↑(∑ t ∈ range (2*T+1), (schedule t).length) : ℝ) ≤
      n*(M:ℝ) + T*((n:ℝ)*(1+d)/p.τ) := by
  have step (r : ℕ) : (n:ℝ) * (p.batch (p.run r)).card +
      ((p.neighbors (p.batch (p.run r))).card:ℝ) * n ≤ (n:ℝ)*(1+d)/p.τ := by
    let Q := p.batch (p.run r)
    have hq : (Q.card:ℝ) ≤ 1/p.τ := batch_card _ _ ht
    have hn : ((p.neighbors Q).card:ℝ) ≤ Q.card*(d:ℝ) := by
      exact_mod_cast neighbors_card p d Q degree
    change (n:ℝ) * Q.card + ((p.neighbors Q).card:ℝ) * n ≤ _
    calc
      _ ≤ n * (Q.card:ℝ) + Q.card * (d:ℝ) * n := by gcongr
      _ = ((n:ℝ)*(1+d)) * Q.card := by ring
      _ ≤ _ := by simpa [div_eq_mul_inv] using
        mul_le_mul_of_nonneg_left hq (show 0 ≤ (n:ℝ)*(1+d) by positivity)
  rw [alternating_count (p.run 0).rows (fun r => p.batch (p.run r))
    (fun r => p.neighbors (p.batch (p.run r))) schedule setup col row]
  push_cast
  have hsetup : ((p.run 0).rows.card:ℝ)*n ≤ (n:ℝ)*M := by
    rw [mul_comm (n:ℝ)]
    gcongr
  apply add_le_add hsetup
  calc
    _ ≤ ∑ _r ∈ range T, (n:ℝ) * (1+d) / p.τ := sum_le_sum (fun r _ => step r)
    _ = _ := by simp

/-- Exact raw count of the history-causal schedule; all lists are those
which determine the operational next-batch strategy. -/
theorem schedule_count {m n : ℕ} (p : Problem m n) (T : ℕ) :
    ∑ t ∈ range (2*T+1), (p.schedule t).length = (p.run 0).rows.card * n +
      ∑ r ∈ range T, (m*(p.batch (p.run r)).card +
        (p.neighbors (p.batch (p.run r))).card*n) := by
  apply alternating_count _ _ _ p.schedule
  · simp [Paper01.Upper.SparseRun.rowCells]
  · intro r; simp [Paper01.Upper.SparseRun.colCells]
  · intro r; simp [Paper01.Upper.SparseRun.rowCells]

theorem operational_raw {n : ℕ} (p : Problem n n) (d M T : ℕ) (ht : 0 < p.τ)
    (degree : ∀ j, (univ.filter (fun i => p.E i j ≠ 0)).card ≤ d)
    (row_count : (p.run 0).rows.card ≤ M) :
    (↑(∑ t ∈ range (2*T+1), (p.schedule t).length) : ℝ) ≤
      n*(M:ℝ) + T*((n:ℝ)*(1+d)/p.τ) := by
  apply raw_schedule_upper p d M T ht degree row_count
  · simp [Paper01.Upper.SparseRun.rowCells]
  · intro r; simp [Paper01.Upper.SparseRun.colCells]
  · intro r; simp [Paper01.Upper.SparseRun.rowCells]

def observedRequests {α : Type*} [DecidableEq α]
    (schedule : ℕ → List α) (steps : ℕ) : List (Finset α) :=
  (List.range steps).map (fun t => (schedule t).toFinset)

theorem sum_observed_le {α : Type*} [DecidableEq α]
    (schedule : ℕ → List α) (steps : ℕ) :
    ((observedRequests schedule steps).map card).sum ≤
      ∑ t ∈ range steps, (schedule t).length := by
  induction steps with
  | zero => simp [observedRequests]
  | succ t ih =>
    simp only [observedRequests, List.range_succ, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero, sum_range_succ]
    exact Nat.add_le_add ih (List.toFinset_card_le _)

theorem operational_cached {n : ℕ} (p : Problem n n) (d M T : ℕ) (ht : 0 < p.τ)
    (degree : ∀ j, (univ.filter (fun i => p.E i j ≠ 0)).card ≤ d)
    (row_count : (p.run 0).rows.card ≤ M) (seen : Finset (Cell n)) :
    let requests := observedRequests p.schedule (2*T+1)
    requests.length = 2*T+1 ∧
    (newCost seen requests : ℝ) ≤ min ((n:ℝ)^2) (n*(M:ℝ) + T*((n:ℝ)*(1+d)/p.τ)) := by
  intro reqs
  refine ⟨by simp [reqs, observedRequests], le_min ?_ ?_⟩
  · exact_mod_cast cache_le_square seen reqs
  · have h := (cache_le_raw seen reqs).trans (sum_observed_le p.schedule (2*T+1))
    exact (show (newCost seen reqs:ℝ) ≤ (↑(∑ t ∈ range (2*T+1), (p.schedule t).length) : ℝ)
      by exact_mod_cast h).trans (operational_raw p d M T ht degree row_count)

#print axioms schedule_count
#print axioms operational_cached
end Paper01.Upper.SparseScheduleCost
