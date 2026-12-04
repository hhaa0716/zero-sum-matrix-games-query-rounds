import NearPrefix
import NearOracle
import AdaptiveTranscript

/-! The simulator for the nested-column hard family in §10 is run against
an arbitrary adaptive batch algorithm after its random tape is fixed.
Batch indices start at zero. When a batch is chosen, the current new row
or the current new column set is still hidden. -/
namespace Paper01.NearSimulation
open Paper01.Adaptive

variable {n : ℕ}

def sim (r : ℕ) (sizes : ℕ → ℕ) (w : World n) (t : ℕ) (q : Cell n) : ℚ :=
  NearOracle.sim r sizes w.1 w.2 t q

def real (r : ℕ) (sizes : ℕ → ℕ) (bit : Bool) (w : World n) (q : Cell n) : ℚ :=
  NearBoards.board r sizes w.1 w.2 bit q.1 q.2

private def positive (r : ℕ) (sizes : ℕ → ℕ) (w : World n) (t : ℕ) (q : Cell n) : Prop :=
  let i := (w.1.symm q.1).val
  let j := (w.2.symm q.2).val
  i < r ∧ 2*i ≤ t ∧ j < sizes i ∧ (t = 2*i ∨ sizes (i+1) ≤ j)

private theorem positive_transfer (r : ℕ) (sizes : ℕ → ℕ)
    (anti : ∀ a b : ℕ, a ≤ b → b ≤ r → sizes b ≤ sizes a)
    (w w' : World n) (t s : ℕ) (ht : t < s) (hs : s ≤ 2*r-1)
    (key : prefixKey sizes s w = prefixKey sizes s w') (q : Cell n) :
    positive r sizes w t q → positive r sizes w' t q := by
  obtain ⟨row,col⟩ := (prefixKey_eq sizes s w w').mp key
  dsimp only [positive]
  rintro ⟨hr,used,inside,phase⟩
  have rowEq := inverse_eq w.1 w'.1 (fun k => k.val < (s+1)/2) row q.1 (by omega)
  rw [←rowEq]
  have depth : s/2 ≤ r := by omega
  have before : (w.1.symm q.1).val ≤ s/2 := by omega
  have upper := inverse_lt_iff w.2 w'.2 col q.2 (anti _ _ before depth)
  refine ⟨hr,used,upper.mp inside,?_⟩
  by_cases active : t = 2*(w.1.symm q.1).val
  · exact Or.inl active
  · have lower := phase.resolve_left active
    have completed : (w.1.symm q.1).val+1 ≤ s/2 := by omega
    have h := inverse_lt_iff w.2 w'.2 col q.2 (anti _ _ completed depth)
    exact Or.inr (le_of_not_gt (fun x => (not_lt_of_ge lower) (h.mpr x)))

/-- Once the batch has been answered, all of its simulated replies depend
only on the enlarged conditioning key, with no hidden order dependence. -/
theorem answer_from_prefix (r : ℕ) (sizes : ℕ → ℕ)
    (anti : ∀ a b : ℕ, a ≤ b → b ≤ r → sizes b ≤ sizes a)
    (w w' : World n) (t s : ℕ) (ht : t < s) (hs : s ≤ 2*r-1)
    (key : prefixKey sizes s w = prefixKey sizes s w') (q : Cell n) :
    sim r sizes w t q = sim r sizes w' t q := by
  have eq := propext (Iff.intro
    (positive_transfer r sizes anti w w' t s ht hs key q)
    (positive_transfer r sizes anti w' w t s ht hs key.symm q))
  unfold sim NearOracle.sim
  exact ite_cond_congr eq

/-- Equality of a prefix determines every previous simulated record. -/
theorem same_simulated_prefix (r : ℕ) (sizes : ℕ → ℕ)
    (anti : ∀ a b : ℕ, a ≤ b → b ≤ r → sizes b ≤ sizes a)
    (ask : Rule (Cell n) ℚ) (w w' : World n) (m s : ℕ) (hm : m ≤ s)
    (hs : s ≤ 2*r-1) (key : prefixKey sizes s w = prefixKey sizes s w') :
    run ask (sim r sizes w) m = run ask (sim r sizes w') m :=
  run_eq_on_simulated_queries ask _ _ m (fun t ht q _ =>
    answer_from_prefix r sizes anti w w' t s (lt_of_lt_of_le ht hm) hs key q)

/-- Choosing an entire batch uses only information visible *before* it. -/
theorem visible_batches (r : ℕ) (sizes : ℕ → ℕ)
    (anti : ∀ a b : ℕ, a ≤ b → b ≤ r → sizes b ≤ sizes a)
    (ask : Rule (Cell n) ℚ) (w w' : World n) (t : ℕ) (ht : t ≤ 2*r-1)
    (key : prefixKey sizes t w = prefixKey sizes t w') :
    ask t (run ask (sim r sizes w) t) = ask t (run ask (sim r sizes w') t) :=
  congrArg (ask t) (same_simulated_prefix r sizes anti ask w w' t t le_rfl ht key)

/-- Outside the bad region along the actual simulated trajectory, either
real matrix gives exactly the same transcript, including repeated cells. -/
theorem run_actual_eq_of_no_region (r : ℕ) (sizes : ℕ → ℕ)
    (anti : ∀ a b : ℕ, a ≤ b → b ≤ r → sizes b ≤ sizes a)
    (ask : Rule (Cell n) ℚ) (w : World n) (bit : Bool) (rounds : ℕ) (hr : rounds ≤ 2*r-1)
    (safe : ∀ t < rounds, ∀ q ∈ ask t (run ask (sim r sizes w) t),
      ¬NearOracle.region r sizes w.1 w.2 t q) :
    run ask (sim r sizes w) rounds = run ask (fun _ => real r sizes bit w) rounds :=
  run_eq_on_simulated_queries ask _ _ rounds (fun t ht q hq =>
    NearOracle.eq_of_safe r sizes w.1 w.2 bit t (lt_of_lt_of_le ht hr) anti q (safe t ht q hq))

/-- The paper's truncation controls all simulated executions, including
histories that cannot occur on either input matrix. The sum counts queried
entries with multiplicity and permits a different budget split on each path. -/
theorem simulated_cost (r : ℕ) (sizes : ℕ → ℕ) (ask : Rule (Cell n) ℚ)
    (w : World n) (cap rounds : ℕ) :
    ∑ t : Fin rounds, ((capped ask cap) t (run (capped ask cap) (sim r sizes w) t)).length ≤ cap := by
  rw [sum_fin_batch_lengths]
  exact capped_budget ask cap (sim r sizes w) rounds

#print axioms same_simulated_prefix
#print axioms run_actual_eq_of_no_region
#print axioms simulated_cost
end Paper01.NearSimulation
