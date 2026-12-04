import DrawCounts
import ColumnSampling
import RowSampling
import SamplingWeights

/-! Per-history draw guarantees with the actual integer draw counts of
`DrawCounts`. Group size may be smaller than the full input dimension. -/

namespace Paper01.DrawApplications

open Finset DrawCounts RowSampling SamplingHit SamplingNet SamplingWeights
open ColumnSampling (Covers failureMass column_sampling_lemma)
open scoped BigOperators Classical

theorem columns {n : ℕ} [NeZero n] (A : Fin n → Fin n → ℝ)
    (unit : ∀ i j, A i j ∈ Set.Icc 0 1) (p : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) {D δ ξ : ℝ}
    (hD : 0 < D) (hδ : 0 < δ) (hξ : 0 < ξ) (hξ' : ξ < 1) :
    failureMass (columnDraws n (netSize n δ) D δ ξ) p (Covers A p D δ) ≤ ξ := by
  have hn : 0 < n := NeZero.pos n
  apply column_sampling_lemma A unit p hp ht D δ ξ hD hδ hξ (netSize n δ) _
    (netSize_pos hn hδ) (positive_draws (k := netSize n δ) hn hD hδ zero_lt_one hξ hξ').1
  · simpa using (net_budgets hn hδ).1
  · simpa using (column_budget (n := n) (k := netSize n δ) (ξ := ξ) hD hδ)

theorem row_cohort {n : ℕ} [NeZero n] {G : Type*} [Fintype G] [Nonempty G] [DecidableEq G]
    (hG : Fintype.card G ≤ n) (A : G → Fin n → ℝ) (unit : ∀ i j, A i j ∈ Set.Icc 0 1)
    (v : ℝ) {δ η ξ : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hξ : 0 < ξ) :
    let N := rowDraws n (netSize n δ) η ξ
    ∑ ω ∈ badRows A v δ η N, drawWeight (uniformWeight G) ω ≤ ξ := by
  have hn : 0 < n := NeZero.pos n
  apply row_sampling_lemma A unit v δ η ξ hδ hξ (netSize_pos hn hδ)
  · have hc : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
    have hg : (Fintype.card G:ℝ) ≤ n := by exact_mod_cast hG
    exact (Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hg (by norm_num))).trans
      (net_budgets hn hδ).2
  · simpa using (row_budget (n := n) (k := netSize n δ) (ξ := ξ) hη)

/-- Use once for the empirical dual strategy, and independently again for
the column distribution used to mark rows. -/
theorem empirical_payoffs {n : ℕ} [NeZero n] {X : Type*} [Fintype X]
    (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (ht : ∑ x, p x = 1)
    (f : Fin n → X → ℝ) (unit : ∀ i x, f i x ∈ Set.Icc 0 1)
    {δ ξ : ℝ} (hδ : 0 < δ) (hξ : 0 < ξ) (hξ' : ξ < 1) :
    ∑ ω ∈ univ.filter (fun ω : Fin (empiricalDraws n δ ξ) → X => ∃ i,
      δ ≤ |empirical (f i) ω - ∑ x, p x * f i x|), drawWeight p ω ≤ ξ := by
  have hn : 0 < n := NeZero.pos n
  have hN := (positive_draws (k := 0) hn zero_lt_one hδ zero_lt_one hξ hξ').2.2
  have hb : (1:ℝ)^2 * Real.log (2*(Fintype.card (Fin n):ℝ)/ξ) ≤ 2*(empiricalDraws n δ ξ:ℝ)*δ^2 := by
    simpa using (empirical_budget hn hδ hξ)
  convert finite_weight_tail p hp ht f 0 1 δ ξ zero_lt_one hδ.le hξ (by simpa using unit) hN hb using 1
  apply Finset.sum_congr
  · ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · intro ω _
    rfl

#print axioms columns
#print axioms row_cohort
#print axioms empirical_payoffs

end Paper01.DrawApplications
