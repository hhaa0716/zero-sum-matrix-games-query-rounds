import ColumnSampling
import EmpiricalStep

/-! One adaptive round of the dense algorithm. The column sample is drawn
first, the two strategies are functions of that sample, and the dual and
payoff-estimation samples are then drawn independently from those strategies.
All local probabilities are exact sums of concrete finite tuple weights. -/

namespace Paper01.DenseLocalLaw

open Finset SamplingHit ColumnSampling EmpiricalStep
open Paper01.Upper.DenseTransfer Paper01.Upper.IntervalSolver
open scoped Classical

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
  [DecidableEq I]

def RoundGood {N k : ℕ} (hk : 0 < k) (A : I → J → ℝ) (known : Set I)
    (p : J → ℝ) (D δ : ℝ) (x : (Fin N → J) → Mix I) (y : (Fin N → J) → Mix J)
    (w : Fin N → J) (r : (Fin k → I) × (Fin k → J)) : Prop :=
  ColumnCover A (Set.range w) (fun j => D*p j) δ ∧
    Accurate hk A (filled A known (Set.range w)) (x w) (y w) δ r

/-- Exact conditional distribution after seeing the first column sample. -/
noncomputable def secondaryWeight {N k : ℕ} (x : (Fin N → J) → Mix I)
    (y : (Fin N → J) → Mix J) (w : Fin N → J) (r : (Fin k → I) × (Fin k → J)) : ℝ :=
  drawWeight (x w).val r.1 * drawWeight (y w).val r.2

omit [Nonempty I] [Nonempty J] [DecidableEq I] in
theorem secondary_total {N k : ℕ} (x : (Fin N → J) → Mix I)
    (y : (Fin N → J) → Mix J) (w : Fin N → J) :
    ∑ r : (Fin k → I) × (Fin k → J), secondaryWeight x y w r = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [secondaryWeight, ← mul_sum, drawWeight_total _ (y w).property.2, mul_one]
  exact drawWeight_total _ (x w).property.2 _

/-- A single finite tuple is first drawn from p, then the two other
coordinates use the strategies selected from that tuple. -/
noncomputable def weight {N k : ℕ} (p : J → ℝ) (x : (Fin N → J) → Mix I)
    (y : (Fin N → J) → Mix J)
    (w : (Fin N → J) × ((Fin k → I) × (Fin k → J))) : ℝ :=
  drawWeight p w.1 * secondaryWeight x y w.1 w.2

omit [Nonempty I] [Nonempty J] [DecidableEq I] in
theorem weight_nonneg {N k : ℕ} (p : J → ℝ) (hp : ∀ j, 0 ≤ p j)
    (x : (Fin N → J) → Mix I) (y : (Fin N → J) → Mix J)
    (w : (Fin N → J) × ((Fin k → I) × (Fin k → J))) : 0 ≤ weight p x y w :=
  mul_nonneg (prod_nonneg (fun j _ => hp (w.1 j)))
    (mul_nonneg (prod_nonneg (fun j _ => (x w.1).property.1 (w.2.1 j)))
      (prod_nonneg (fun j _ => (y w.1).property.1 (w.2.2 j))))

omit [Nonempty I] [Nonempty J] [DecidableEq I] in
theorem weight_total {N k : ℕ} (p : J → ℝ) (pt : ∑ j, p j = 1)
    (x : (Fin N → J) → Mix I) (y : (Fin N → J) → Mix J) :
    ∑ w : (Fin N → J) × ((Fin k → I) × (Fin k → J)), weight p x y w = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [weight, ← mul_sum, secondary_total, mul_one]
  exact drawWeight_total _ pt _

/-- The probability of any of the three failures in one actual adaptive
column/dual/estimation round is at most 3ξ. The strategies x,y may depend
on the columns drawn in the first part of that same round. -/
theorem triple_failure_of_cover (A : I → J → ℝ) (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (known : Set I) (p : J → ℝ) (hp : ∀ j, 0 ≤ p j) (pt : ∑ j, p j = 1)
    (D δ ξ : ℝ) (hδ : 0 < δ) (hξ : 0 < ξ) {k N : ℕ} (hk : 0 < k)
    (firstCall : failureMass N p
      (fun w => ColumnCover A (Set.range w) (fun j => D*p j) δ) ≤ ξ)
    (x : (Fin N → J) → Mix I) (y : (Fin N → J) → Mix J)
    (budgetI : Real.log (2*(Fintype.card I:ℝ)/ξ) ≤ 2*k*δ^2)
    (budgetJ : Real.log (2*(Fintype.card J:ℝ)/ξ) ≤ 2*k*δ^2) :
    ∑ w : Fin N → J, drawWeight p w *
        (∑ r ∈ univ.filter (fun r => ¬ RoundGood hk A known p D δ x y w r),
           secondaryWeight x y w r) ≤ 3*ξ := by
  classical
  let ok (w : Fin N → J) := ColumnCover A (Set.range w) (fun j => D*p j) δ
  let bad (w : Fin N → J) :=
    univ.filter (fun r => ¬ RoundGood hk A known p D δ x y w r)
  have clip : (∑ w ∈ univ.filter (fun w => ¬ ok w), drawWeight p w) ≤ ξ := firstCall
  have ub (w : Fin N → J) :
      ∑ r ∈ bad w, secondaryWeight x y w r ≤ (if ok w then 0 else 1) + 2*ξ := by
    by_cases cover : ok w
    · have hbad : bad w = univ.filter (fun r => ¬ Accurate hk A (filled A known (Set.range w))
          (x w) (y w) δ r) := by
        ext r
        simp [bad, RoundGood, (show ColumnCover A (Set.range w) (fun j => D*p j) δ from cover)]
      rw [hbad, if_pos cover, zero_add]
      exact dual_and_estimates hk A hA known (Set.range w) (x w) (y w) δ ξ hδ.le hξ budgetI budgetJ
    · have hbad : bad w = univ := by
        ext r
        simp [bad, RoundGood, (show ¬ ColumnCover A (Set.range w) (fun j => D*p j) δ from cover)]
      rw [hbad, if_neg cover, secondary_total]
      linarith
  have zeroOne (w : Fin N → J) : drawWeight p w * (if ok w then 0 else 1) =
      (if ¬ ok w then drawWeight p w else 0) := by
    by_cases h : ok w <;> simp [h]
  calc
    _ ≤ ∑ w : Fin N → J, drawWeight p w * ((if ok w then 0 else 1) + 2*ξ) := by
      apply sum_le_sum
      intro w _
      exact mul_le_mul_of_nonneg_left (ub w) (prod_nonneg (fun i _ => hp (w i)))
    _ = (∑ w ∈ univ.filter (fun w => ¬ ok w), drawWeight p w) + 2*ξ := by
      simp_rw [mul_add, sum_add_distrib, zeroOne, ← sum_mul, drawWeight_total _ pt, one_mul,
        sum_filter]
    _ ≤ _ := by linarith

theorem triple_failure (A : I → J → ℝ) (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (known : Set I) (p : J → ℝ) (hp : ∀ j, 0 ≤ p j) (pt : ∑ j, p j = 1)
    (D δ ξ : ℝ) (hD : 0 < D) (hδ : 0 < δ) (hξ : 0 < ξ)
    {k N : ℕ} (hk : 0 < k) (hN : N = sampleSize (Fintype.card I) (Fintype.card J) D δ ξ)
    (x : (Fin N → J) → Mix I) (y : (Fin N → J) → Mix J)
    (budgetI : Real.log (2*(Fintype.card I:ℝ)/ξ) ≤ 2*k*δ^2)
    (budgetJ : Real.log (2*(Fintype.card J:ℝ)/ξ) ≤ 2*k*δ^2) :
    ∑ w : Fin N → J, drawWeight p w *
        (∑ r ∈ univ.filter (fun r => ¬ RoundGood hk A known p D δ x y w r),
           secondaryWeight x y w r) ≤ 3*ξ := by
  subst N
  exact triple_failure_of_cover A hA known p hp pt D δ ξ hδ hξ hk
    (transfer_cover_failure A hA p hp pt D δ ξ hD hδ hξ) x y budgetI budgetJ

/-- The same concrete local failure probability as a sum over triples
instead of the iterated conditional probabilities. -/
theorem flat_failure_of_cover (A : I → J → ℝ) (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (known : Set I) (p : J → ℝ) (hp : ∀ j, 0 ≤ p j) (pt : ∑ j, p j = 1)
    (D δ ξ : ℝ) (hδ : 0 < δ) (hξ : 0 < ξ) {k N : ℕ} (hk : 0 < k)
    (firstCall : failureMass N p
      (fun w => ColumnCover A (Set.range w) (fun j => D*p j) δ) ≤ ξ)
    (x : (Fin N → J) → Mix I) (y : (Fin N → J) → Mix J)
    (budgetI : Real.log (2*(Fintype.card I:ℝ)/ξ) ≤ 2*k*δ^2)
    (budgetJ : Real.log (2*(Fintype.card J:ℝ)/ξ) ≤ 2*k*δ^2) :
    ∑ w ∈ univ.filter (fun w : (Fin N → J) × ((Fin k → I) × (Fin k → J)) => ¬ RoundGood hk A known p D δ x y w.1 w.2),
        weight p x y w ≤ 3*ξ := by
  classical
  have ub := triple_failure_of_cover A hA known p hp pt D δ ξ hδ hξ hk firstCall x y budgetI budgetJ
  rw [sum_filter, Fintype.sum_prod_type]
  simpa only [sum_filter, mul_sum, mul_ite, mul_zero, weight] using ub

theorem flat_failure (A : I → J → ℝ) (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (known : Set I) (p : J → ℝ) (hp : ∀ j, 0 ≤ p j) (pt : ∑ j, p j = 1)
    (D δ ξ : ℝ) (hD : 0 < D) (hδ : 0 < δ) (hξ : 0 < ξ)
    {k N : ℕ} (hk : 0 < k) (hN : N = sampleSize (Fintype.card I) (Fintype.card J) D δ ξ)
    (x : (Fin N → J) → Mix I) (y : (Fin N → J) → Mix J)
    (budgetI : Real.log (2*(Fintype.card I:ℝ)/ξ) ≤ 2*k*δ^2)
    (budgetJ : Real.log (2*(Fintype.card J:ℝ)/ξ) ≤ 2*k*δ^2) :
    ∑ w ∈ univ.filter (fun w : (Fin N → J) × ((Fin k → I) × (Fin k → J)) => ¬ RoundGood hk A known p D δ x y w.1 w.2),
        weight p x y w ≤ 3*ξ := by
  subst N
  exact flat_failure_of_cover A hA known p hp pt D δ ξ hδ hξ hk
    (transfer_cover_failure A hA p hp pt D δ ξ hD hδ hξ) x y budgetI budgetJ

#print axioms triple_failure
#print axioms flat_failure_of_cover

end Paper01.DenseLocalLaw
