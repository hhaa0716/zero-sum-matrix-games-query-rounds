import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Paper 01, §§6–7. The discovery and payoff analysis for one fixed real row.
The active columns, read rows, and the charged round are defined directly
from the candidates actually chosen in the preceding rounds. -/

namespace Paper01.Upper.SparsePayoff

open Finset
open scoped Classical

variable {J : Type*} [Fintype J]

/-- The columns not previously queried as threshold columns. -/
noncomputable def available (τ : ℝ) (y : ℕ → J → ℝ) (r : ℕ) : Finset J :=
  univ.filter fun j => ∀ u < r, y u j < τ

@[simp] theorem mem_available (τ : ℝ) (y : ℕ → J → ℝ) (r : ℕ) (j : J) :
    j ∈ available τ y r ↔ ∀ u < r, y u j < τ := by
  simp [available]

theorem available_succ (τ : ℝ) (y : ℕ → J → ℝ) (r : ℕ) :
    available τ y (r+1) = (available τ y r).filter (fun j => y r j < τ) := by
  ext j
  simp only [mem_available, mem_filter]
  constructor
  · exact fun h => ⟨fun i hi => h i (by omega), h r (by omega)⟩
  · rintro ⟨h, hr⟩ i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · exact h i hlt
    · exact hr

/-- Includes columns at exact equality, as in the paper. -/
noncomputable def batch (τ : ℝ) (y : ℕ → J → ℝ) (r : ℕ) : Finset J :=
  (available τ y r).filter (fun j => τ ≤ y r j)

/-- Only strict inequalities contribute to the extra mass. -/
noncomputable def heavy (τ : ℝ) (y : ℕ → J → ℝ) (r : ℕ) : Finset J :=
  (available τ y r).filter (fun j => τ < y r j)

noncomputable def mass (τ : ℝ) (y : ℕ → J → ℝ) (r : ℕ) : ℝ :=
  ∑ j ∈ heavy τ y r, y r j

noncomputable def support (E : J → ℝ) : Finset J :=
  univ.filter (fun j => E j ≠ 0)

/-- The algorithm reads all rows of baseline above t at initialization and
all neighbors of earlier threshold columns before each later candidate. -/
def Read (E : J → ℝ) (b t τ : ℝ) (y : ℕ → J → ℝ) (r : ℕ) : Prop :=
  t < b ∨ ∃ u < r, ∃ j ∈ batch τ y u, E j ≠ 0

def Charge (E : J → ℝ) (b t τ : ℝ) (y : ℕ → J → ℝ) (r : ℕ) : Prop :=
  ¬Read E b t τ y r ∧ ∃ j ∈ batch τ y r, E j ≠ 0

/-- Every retired column was first queried at a concrete earlier round. -/
theorem earlier_batch_of_not_available {τ : ℝ} {y : ℕ → J → ℝ} {r : ℕ} {j : J}
    (hj : j ∉ available τ y r) : ∃ u < r, j ∈ batch τ y u := by
  classical
  simp only [mem_available, not_forall] at hj
  obtain ⟨i, hi, he⟩ := by simpa only [Classical.not_imp, not_lt] using hj
  let h : ∃ u, τ ≤ y u j := ⟨i, he⟩
  refine ⟨Nat.find h, (Nat.find_min' h he).trans_lt hi, ?_⟩
  apply mem_filter.mpr
  exact ⟨(mem_available ..).2 (fun u hu => lt_of_not_ge (Nat.find_min h hu)),
    Nat.find_spec h⟩

theorem charge_unique {E : J → ℝ} {b t τ : ℝ} {y : ℕ → J → ℝ} {r s : ℕ}
    (hr : Charge E b t τ y r) (hs : Charge E b t τ y s) : r = s := by
  rcases lt_trichotomy r s with hrs | he | hsr
  · exact False.elim (hs.1 (Or.inr ⟨r, hrs, hr.2⟩))
  · exact he
  · exact False.elim (hr.1 (Or.inr ⟨s, hsr, hs.2⟩))

theorem charge_card_le_one (E : J → ℝ) (b t τ : ℝ) (y : ℕ → J → ℝ) (T : ℕ) :
    ((range T).filter (Charge E b t τ y)).card ≤ 1 := by
  apply card_le_one.mpr
  intro r hr s hs
  exact charge_unique (mem_filter.mp hr).2 (mem_filter.mp hs).2

/-- A nonzero residual of a still-unread row belongs to an available
column. This follows from the update rule, including tied threshold columns. -/
theorem available_of_unread {E : J → ℝ} {b t τ : ℝ} {y : ℕ → J → ℝ} {r : ℕ}
    (hn : ¬Read E b t τ y r) {j : J} (he : E j ≠ 0) : j ∈ available τ y r := by
  by_contra hj
  obtain ⟨u, hu, hm⟩ := earlier_batch_of_not_available hj
  exact hn (Or.inr ⟨u, hu, j, hm, he⟩)

/-- Performance on the *actual* row. The only feasibility assumptions are
the two inequalities imposed by the algorithm in the current round.
No single-charge or residual-size conclusion is assumed. -/
theorem row_payoff {E c : J → ℝ} {b t τ U v : ℝ} {d r : ℕ} {y : ℕ → J → ℝ}
    (hτ : 0 ≤ τ) (hU : 0 ≤ U) (hE : ∀ j, E j ≤ U)
    (hdeg : (support E).card ≤ d) (hy : ∀ j, 0 ≤ y r j)
    (hread : Read E b t τ y r → ∑ j, y r j * (b + c j + E j) ≤ v)
    (hvirt : ∑ j, y r j * (t + c j) ≤ v) :
    ∑ j, y r j * (b + c j + E j) ≤
      v + U * (d : ℝ) * τ + (if Charge E b t τ y r then U * mass τ y r else 0) := by
  classical
  have hpos : 0 ≤ U * (d : ℝ) * τ := by positivity
  by_cases hR : Read E b t τ y r
  · have hn : ¬Charge E b t τ y r := fun h => h.1 hR
    rw [if_neg hn]
    linarith [hread hR]
  have hbt : b ≤ t := le_of_not_gt (fun h => hR (Or.inl h))
  have base : ∑ j, y r j * (b + c j) ≤ v :=
    (sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (by linarith) (hy j))).trans hvirt
  have cardBound : ((support E).card : ℝ) * (U*τ) ≤ (d : ℝ) * (U*τ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg) (mul_nonneg hU hτ)
  have isHeavy {j : J} (e : E j ≠ 0) (hj : τ < y r j) :
      j ∈ heavy τ y r := mem_filter.mpr ⟨available_of_unread hR e, hj⟩
  have ch_of_heavy {j : J} (e : E j ≠ 0) (hj : τ < y r j) :
      Charge E b t τ y r := ⟨hR, j, mem_filter.mpr ⟨available_of_unread hR e, hj.le⟩, e⟩
  let p (j : J) := if j ∈ support E then U*τ else 0
  let q (j : J) := if j ∈ heavy τ y r then U*y r j else 0
  have pp : (∑ j, p j) = (support E).card * (U*τ) := by
    simp [p]
  have qq : (∑ j, q j) = U*mass τ y r := by
    simp [q, mass, Finset.mul_sum]
  have pnon (j : J) : 0 ≤ p j := by dsimp [p]; split <;> positivity
  have qnon (j : J) : 0 ≤ q j := by
    dsimp [q]; split
    · exact mul_nonneg hU (hy j)
    · exact le_rfl
  have psmall {j : J} (e : E j ≠ 0) (hj : y r j ≤ τ) : y r j * E j ≤ p j := by
    have hmem : j ∈ support E := by simp [support, e]
    rw [show p j = U*τ by simp [p, hmem]]
    calc y r j * E j ≤ y r j * U := mul_le_mul_of_nonneg_left (hE j) (hy j)
         _ = U * y r j := mul_comm ..
         _ ≤ U * τ := mul_le_mul_of_nonneg_left hj hU
  simp_rw [mul_add (y r _) (b + c _) (E _)]
  rw [sum_add_distrib]
  by_cases hC : Charge E b t τ y r
  · rw [if_pos hC]
    have bound : (∑ j, y r j * E j) ≤ ∑ j, (p j + q j) := by
      apply sum_le_sum
      intro j _
      by_cases e : E j = 0
      · simpa [e] using add_nonneg (pnon j) (qnon j)
      by_cases hj : τ < y r j
      · have hmem := isHeavy e hj
        calc y r j * E j ≤ y r j * U := mul_le_mul_of_nonneg_left (hE j) (hy j)
             _ = q j := by simp [q, hmem, mul_comm]
             _ ≤ p j + q j := le_add_of_nonneg_left (pnon j)
      · exact (psmall e (le_of_not_gt hj)).trans (le_add_of_nonneg_right (qnon j))
    rw [sum_add_distrib, pp, qq] at bound
    linarith [show (d : ℝ)*(U*τ) = U*d*τ by ring]
  · rw [if_neg hC]
    have bound : (∑ j, y r j * E j) ≤ ∑ j, p j := by
      apply sum_le_sum
      intro j _
      by_cases e : E j = 0
      · simpa [e] using pnon j
      exact psmall e (le_of_not_gt (fun hj => hC (ch_of_heavy e hj)))
    rw [pp] at bound
    linarith [show (d : ℝ)*(U*τ) = U*d*τ by ring]

#print axioms row_payoff
#print axioms charge_card_le_one

end Paper01.Upper.SparsePayoff
