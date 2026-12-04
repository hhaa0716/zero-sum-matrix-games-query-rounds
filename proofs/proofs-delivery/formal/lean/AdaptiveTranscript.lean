import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs

/-!
# Adaptive batch transcripts for the Section 8 lower bound

Fixing the algorithm's private coins gives a deterministic query rule. A
round of its transcript records every queried cell together with the answer.
The proof below compares both choices of the hidden bit with a single
simulator. It does not assume that the real algorithm issues a fixed list
of queries, or that its rounds are independent.
-/

namespace Paper01.Adaptive

open scoped Classical

abbrev Transcript (Cell Answer : Type*) := List (List (Cell × Answer))

/-- The current round number and all prior replies are available before a
batch is issued. The answers within the current batch are not. -/
abbrev Rule (Cell Answer : Type*) :=
  ℕ → Transcript Cell Answer → List Cell

variable {Cell Answer : Type*}

/-- A time-dependent oracle allows the simulator to expose a longer path
prefix in each round. A real matrix is a time-independent oracle. The
newest batch is stored first. -/
def run (ask : Rule Cell Answer) (oracle : ℕ → Cell → Answer) :
    ℕ → Transcript Cell Answer
  | 0 => []
  | t+1 =>
    let history := run ask oracle t
    ((ask t history).map (fun q => (q, oracle t q))) :: history

/-- Two runs agree if their oracles agree on the simulator's actual queries.
In particular, agreement need not hold on cells that were never read. -/
theorem run_eq_on_simulated_queries (ask : Rule Cell Answer)
    (sim real : ℕ → Cell → Answer) (rounds : ℕ)
    (agree : ∀ t < rounds, ∀ q ∈ ask t (run ask sim t), sim t q = real t q) :
    run ask sim rounds = run ask real rounds := by
  induction rounds with
  | zero => rfl
  | succ t ih =>
    have prior := ih (fun j hj q hq => agree j (by omega) q hq)
    simp only [run]
    rw [← prior]
    congr 1
    apply List.map_congr_left
    intro q hq
    rw [agree t (by omega) q hq]

/-- The bad event is phrased entirely in terms of the simulated history.
It is exactly the event that some simulated query detects an answer for
which at least one of the two real inputs would disagree. -/
def Hit (ask : Rule Cell Answer) (sim : ℕ → Cell → Answer)
    (zero one : Cell → Answer) (rounds : ℕ) : Prop :=
  ∃ t < rounds, ∃ q ∈ ask t (run ask sim t),
    sim t q ≠ zero q ∨ sim t q ≠ one q

theorem bit_runs_eq_unless_hit (ask : Rule Cell Answer)
    (sim : ℕ → Cell → Answer) (zero one : Cell → Answer) (rounds : ℕ)
    (noHit : ¬ Hit ask sim zero one rounds) :
    run ask (fun _ => zero) rounds = run ask (fun _ => one) rounds := by
  have left := run_eq_on_simulated_queries ask sim (fun _ => zero) rounds
    (fun t ht q hq => by
      by_contra h
      exact noHit ⟨t, ht, q, hq, Or.inl h⟩)
  have right := run_eq_on_simulated_queries ask sim (fun _ => one) rounds
    (fun t ht q hq => by
      by_contra h
      exact noHit ⟨t, ht, q, hq, Or.inr h⟩)
  exact left.symm.trans right

/-- The two closed error intervals cannot contain the same estimate. -/
theorem not_correct_for_both {a b s estimate : ℝ} (gap : 2 * s < b - a)
    (ha : |estimate - a| ≤ s) (hb : |estimate - b| ≤ s) : False := by
  have h₁ := (abs_le.mp ha).2
  have h₂ := (abs_le.mp hb).1
  linarith

/-- A world specifies the hidden labels and the algorithm's whole random
tape; the paired inputs differ only through their payoff oracles. Values
are parameters so the counting argument can use any independently proved
separation, in particular the path value gap from the paper. -/
structure Experiment (Cell Answer World : Type*) where
  ask : World → Rule Cell Answer
  sim : World → ℕ → Cell → Answer
  oracle : Bool → World → Cell → Answer
  output : World → Transcript Cell Answer → ℝ
  rounds : ℕ

variable {World : Type*}

def Experiment.bad (e : Experiment Cell Answer World) (w : World) : Prop :=
  Hit (e.ask w) (e.sim w) (e.oracle false w) (e.oracle true w) e.rounds

def Experiment.estimate (e : Experiment Cell Answer World) (b : Bool) (w : World) : ℝ :=
  e.output w (run (e.ask w) (fun _ => e.oracle b w) e.rounds)

theorem Experiment.estimate_eq_of_not_bad (e : Experiment Cell Answer World)
    (w : World) (h : ¬ e.bad w) : e.estimate false w = e.estimate true w :=
  congrArg (e.output w) (bit_runs_eq_unless_hit _ _ _ _ _ h)

/-- The number of successful bit/world pairs is at most the number of
worlds plus the number of bad worlds. Thus, for a fair bit and uniformly
sampled worlds, average success is at most 1/2 + Pr[bad]/2. This is an
exact integer statement and also applies to any selected finite sample. -/
theorem Experiment.success_count_le (e : Experiment Cell Answer World)
    (worlds : Finset World) (v₀ v₁ s : ℝ) (gap : 2 * s < v₁ - v₀) :
    (∑ w ∈ worlds, if |e.estimate false w - v₀| ≤ s then 1 else 0) +
      (∑ w ∈ worlds, if |e.estimate true w - v₁| ≤ s then 1 else 0) ≤
      worlds.card + (∑ w ∈ worlds, if e.bad w then 1 else 0) := by
  classical
  rw [← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ w ∈ worlds, (1 + (if e.bad w then 1 else 0) : ℕ) := by
      apply Finset.sum_le_sum
      intro w _
      by_cases hbad : e.bad w
      · simp only [if_pos hbad]
        split_ifs <;> omega
      · have heq := e.estimate_eq_of_not_bad w hbad
        by_cases h₀ : |e.estimate false w - v₀| ≤ s
        · have h₁ : ¬ |e.estimate true w - v₁| ≤ s := by
            rw [← heq]
            exact not_correct_for_both gap h₀
          simp [hbad, h₀, h₁]
        · simp only [if_neg hbad, if_neg h₀]
          split_ifs <;> omega
    _ = _ := by rw [Finset.sum_add_distrib]; simp

/-- Total number of entries requested, including repeated queries. -/
def queryCount : Transcript Cell Answer → ℕ
  | [] => 0
  | batch :: prior => batch.length + queryCount prior

@[simp] theorem run_length (ask : Rule Cell Answer)
    (oracle : ℕ → Cell → Answer) (t : ℕ) : (run ask oracle t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [run, ih]

theorem queryCount_succ (ask : Rule Cell Answer)
    (oracle : ℕ → Cell → Answer) (t : ℕ) :
    queryCount (run ask oracle (t+1)) =
      (ask t (run ask oracle t)).length + queryCount (run ask oracle t) := by
  simp [run, queryCount]

/-- On each individual trajectory, summing the adaptive batch sizes charges
exactly the queries actually made, even if batch sizes depend on past replies. -/
theorem sum_range_batch_lengths (ask : Rule Cell Answer)
    (oracle : ℕ → Cell → Answer) (rounds : ℕ) :
    ∑ t ∈ Finset.range rounds, (ask t (run ask oracle t)).length =
      queryCount (run ask oracle rounds) := by
  induction rounds with
  | zero => simp [run, queryCount]
  | succ t ih => rw [Finset.sum_range_succ, ih, queryCount_succ, Nat.add_comm]

theorem sum_fin_batch_lengths (ask : Rule Cell Answer)
    (oracle : ℕ → Cell → Answer) (rounds : ℕ) :
    ∑ t : Fin rounds, (ask t (run ask oracle t)).length =
      queryCount (run ask oracle rounds) :=
  (Fin.sum_univ_eq_sum_range _ _).trans (sum_range_batch_lengths ask oracle rounds)

/-- A skipped over-budget batch is recorded as empty in the padded transcript.
Its size discrepancy with the original rule persists in the recorded history. -/
def follows (ask : Rule Cell Answer) : Transcript Cell Answer → Bool
  | [] => true
  | batch :: h => follows ask h && decide (batch.length = (ask h.length h).length)

@[simp] theorem follows_run (ask : Rule Cell Answer)
    (oracle : ℕ → Cell → Answer) (t : ℕ) : follows ask (run ask oracle t) = true := by
  induction t with
  | zero => rfl
  | succ t ih => simp [run, follows, ih]

/-- Issue no queries once a full batch would overspend the budget.
Early termination is represented by padding subsequent rounds with empty batches. -/
def capped (ask : Rule Cell Answer) (cap : ℕ) : Rule Cell Answer :=
  fun t h => if follows ask h = true ∧ (ask t h).length + queryCount h ≤ cap
             then ask t h else []

theorem capped_budget (ask : Rule Cell Answer) (cap : ℕ)
    (oracle : ℕ → Cell → Answer) (rounds : ℕ) :
    queryCount (run (capped ask cap) oracle rounds) ≤ cap := by
  induction rounds with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    rw [queryCount_succ]
    let h := run (capped ask cap) oracle t
    change (capped ask cap t h).length + queryCount h ≤ cap
    by_cases ok : follows ask h = true ∧ (ask t h).length + queryCount h ≤ cap
    · rw [show capped ask cap t h = ask t h from if_pos ok]
      exact ok.2
    · rw [show capped ask cap t h = [] from if_neg ok]
      simpa only [List.length_nil, Nat.zero_add] using ih

/-- If the original run is affordable, truncation preserves the *entire*
transcript, hence also any estimator or strategy computed from it. -/
theorem capped_run_eq_when_affordable (ask : Rule Cell Answer) (cap : ℕ)
    (oracle : ℕ → Cell → Answer) (rounds : ℕ)
    (affordable : queryCount (run ask oracle rounds) ≤ cap) :
    run (capped ask cap) oracle rounds = run ask oracle rounds := by
  induction rounds with
  | zero => rfl
  | succ t ih =>
    rw [queryCount_succ] at affordable
    have prior := ih (by omega)
    simp only [run]
    rw [prior]
    simp [capped, affordable]

#print axioms run_eq_on_simulated_queries
#print axioms bit_runs_eq_unless_hit
#print axioms Experiment.success_count_le
#print axioms capped_budget
#print axioms capped_run_eq_when_affordable

end Paper01.Adaptive
