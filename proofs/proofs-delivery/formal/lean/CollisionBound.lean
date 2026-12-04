import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic

/-!
# Hidden path: counting collisions after a fixed prefix

After fixing a simulated prefix, use the still-available row and column labels
as the finite types `R` and `C`. Two independent uniform permutations assign
unused row and column labels to previously unexposed positions. Multiple edges
may share endpoints; no independence between the edges is assumed.

The main bound counts completions hitting a fixed batch. Restrict a batch to
the unused row-column grid before applying the bound: an edge whose endpoints
are both unrevealed cannot hit any cell outside this grid.
-/

namespace Lean01.CollisionBound

open Finset

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

abbrev Completion (R C : Type*) := Equiv.Perm R × Equiv.Perm C

def endpoint (p : R × C) (w : Completion R C) : R × C :=
  (w.1 p.1, w.2 p.2)

noncomputable def hitAt (p : R × C) (queries : Finset (R × C)) : Finset (Completion R C) := by
  classical
  exact univ.filter (fun w => endpoint p w ∈ queries)

noncomputable def collisions (edges queries : Finset (R × C)) : Finset (Completion R C) := by
  classical
  exact edges.biUnion (fun p => hitAt p queries)

private theorem fiber_card_eq (p u v : R × C) :
    (univ.filter (fun w : Completion R C => endpoint p w = u)).card =
    (univ.filter (fun w : Completion R C => endpoint p w = v)).card := by
  classical
  let exchange (w : Completion R C) : Completion R C :=
    (w.1.trans (Equiv.swap u.1 v.1), w.2.trans (Equiv.swap u.2 v.2))
  have twice (w : Completion R C) : exchange (exchange w) = w := by
    apply Prod.ext <;> apply Equiv.ext <;> intro x <;> simp [exchange]
  apply Finset.card_bij' (fun w _ => exchange w) (fun w _ => exchange w)
  · intro w hw
    have h := (mem_filter.mp hw).2
    have hr := congrArg Prod.fst h
    have hc := congrArg Prod.snd h
    change w.1 p.1 = u.1 at hr
    change w.2 p.2 = u.2 at hc
    apply mem_filter.mpr
    exact ⟨mem_univ _, by simp [exchange, endpoint, hr, hc]⟩
  · intro w hw
    have h := (mem_filter.mp hw).2
    have hr := congrArg Prod.fst h
    have hc := congrArg Prod.snd h
    change w.1 p.1 = v.1 at hr
    change w.2 p.2 = v.2 at hc
    apply mem_filter.mpr
    exact ⟨mem_univ _, by simp [exchange, endpoint, hr, hc]⟩
  · exact fun w _ => twice w
  · exact fun w _ => twice w

/-- Uniformity of an unrevealed edge on the whole remaining rectangle. -/
theorem hitAt_count (p : R × C) (queries : Finset (R × C)) :
    (hitAt p queries).card * Fintype.card (R × C) =
      queries.card * Fintype.card (Completion R C) := by
  classical
  let f (q : R × C) := (univ.filter (fun w : Completion R C => endpoint p w = q)).card
  have count (s : Finset (R × C)) : (hitAt p s).card = s.card * f p := by
    change (univ.filter (fun w : Completion R C => endpoint p w ∈ s)).card = _
    rw [← sum_card_fiberwise_eq_card_filter]
    exact sum_const_nat (fun q _ => fiber_card_eq p q p)
  have whole : Fintype.card (Completion R C) = Fintype.card (R × C) * f p := by
    simpa [hitAt] using count univ
  rw [count, whole]
  ac_rfl

/-- Finite union bound (with no independence hypothesis between distinct edges).
This is the probability inequality after multiplication by both sample-space sizes. -/
theorem batch_count (edges queries : Finset (R × C)) :
    (collisions edges queries).card * Fintype.card (R × C) ≤
      (edges.card * queries.card) * Fintype.card (Completion R C) := by
  classical
  calc
    _ ≤ (∑ p ∈ edges, (hitAt p queries).card) * Fintype.card (R × C) :=
      Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ p ∈ edges, ((hitAt p queries).card * Fintype.card (R × C)) := Finset.sum_mul ..
    _ = ∑ _p ∈ edges, queries.card * Fintype.card (Completion R C) := by
      apply sum_congr rfl
      exact fun p _ => hitAt_count p queries
    _ = _ := by simp [Nat.mul_assoc]

/-- If each side has at least `m` unused labels, a batch of `q` cells hits one
of at most `d` missing edges with probability at most `d * q / m²`. -/
theorem batch_probability (edges queries : Finset (R × C)) (d q m : ℕ)
    (hd : edges.card ≤ d) (hq : queries.card ≤ q) (hm : 0 < m)
    (hr : m ≤ Fintype.card R) (hc : m ≤ Fintype.card C) :
    ((collisions edges queries).card : ℚ) / Fintype.card (Completion R C) ≤
      ((d * q : ℕ) : ℚ) / (m : ℚ)^2 := by
  classical
  have size : m*m ≤ Fintype.card (R × C) := by
    simpa [Fintype.card_prod] using Nat.mul_le_mul hr hc
  have bound := calc
    (collisions edges queries).card * (m*m)
        ≤ (collisions edges queries).card * Fintype.card (R × C) :=
          Nat.mul_le_mul_left _ size
    _ ≤ (edges.card * queries.card) * Fintype.card (Completion R C) :=
          batch_count edges queries
    _ ≤ (d*q) * Fintype.card (Completion R C) := Nat.mul_le_mul_right _ (Nat.mul_le_mul hd hq)
  have hsample : (0 : ℚ) < Fintype.card (Completion R C) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Completion R C))
  apply (div_le_div_iff₀ hsample (by positivity)).2
  rw [pow_two]
  exact_mod_cast bound

/-- A form directly usable on a prefix fiber of a bigger sample space.
For each missing edge and cell, the number of completions realizing the edge
at that cell is bounded by `worlds.card / denom` (stated without division).
The conclusion permits arbitrary dependence among missing edges. -/
theorem cellwise_batch_count {Ω E X : Type*} [DecidableEq Ω] [DecidableEq X]
    (worlds : Finset Ω) (edges : Finset E) (queries : Finset X)
    (label : E → Ω → X) (denom : ℕ)
    (hcell : ∀ e ∈ edges, ∀ x ∈ queries,
      (worlds.filter (fun w => label e w = x)).card * denom ≤ worlds.card) :
    (edges.biUnion (fun e => worlds.filter (fun w => label e w ∈ queries))).card * denom ≤
      (edges.card * queries.card) * worlds.card := by
  classical
  have hedge (e : E) (he : e ∈ edges) :
      (worlds.filter (fun w => label e w ∈ queries)).card * denom ≤
        queries.card * worlds.card := by
    rw [← sum_card_fiberwise_eq_card_filter, sum_mul]
    simpa using sum_le_sum (s := queries) (fun x hx => hcell e he x hx)
  calc
    _ ≤ (∑ e ∈ edges, (worlds.filter (fun w => label e w ∈ queries)).card) * denom :=
      Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = _ := Finset.sum_mul ..
    _ ≤ ∑ _e ∈ edges, queries.card * worlds.card := sum_le_sum hedge
    _ = _ := by simp [Nat.mul_assoc]

/-- Aggregate the conditional bounds on *simulated* prefixes, with a different
batch size at each prefix. Costs are bounded per completed simulation.
The result uses the total budget once: no factor for the number of rounds. -/
theorem adaptive_count {Ω T P : Type*} [Fintype Ω] [Fintype T] [Fintype P]
    [DecidableEq Ω] [DecidableEq P]
    (prefixAt : T → Ω → P) (cost : T → P → ℕ) (bad : T → Finset Ω)
    (denom d budget : ℕ)
    (localBound : ∀ t p, ((bad t).filter (fun w => prefixAt t w = p)).card * denom ≤
      (univ.filter (fun w => prefixAt t w = p)).card * (d * cost t p))
    (limit : ∀ w, ∑ t, cost t (prefixAt t w) ≤ budget) :
    (univ.biUnion bad).card * denom ≤ Fintype.card Ω * (d * budget) := by
  classical
  have ht (t : T) : (bad t).card * denom ≤ ∑ w, d * cost t (prefixAt t w) := by
    calc
      _ = (∑ p, ((bad t).filter (fun w => prefixAt t w = p)).card) * denom := by
        rw [sum_card_fiberwise_eq_card_filter]; simp
      _ = _ := Finset.sum_mul ..
      _ ≤ ∑ p, (univ.filter (fun w => prefixAt t w = p)).card * (d * cost t p) :=
        sum_le_sum (fun p _ => localBound t p)
      _ = _ := by
        simpa using Finset.sum_fiberwise' univ (prefixAt t) (fun p => d * cost t p)
  calc
    _ ≤ (∑ t, (bad t).card) * denom := Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = _ := Finset.sum_mul ..
    _ ≤ ∑ t, ∑ w, d * cost t (prefixAt t w) := sum_le_sum (fun t _ => ht t)
    _ = ∑ w, d * ∑ t, cost t (prefixAt t w) := by
      rw [sum_comm]
      simp only [mul_sum]
    _ ≤ ∑ _w : Ω, d * budget := sum_le_sum (fun w _ => Nat.mul_le_mul_left _ (limit w))
    _ = _ := by simp

end Lean01.CollisionBound
