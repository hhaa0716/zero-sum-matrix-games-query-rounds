import SamplingWeights
import DenseTransfer
import ZeroErrorSampling

/-! Article 01, §3. On the same fresh batch the algorithm draws rows from the
dual LP solution and columns from the primal solution. Each estimate is
computed from the corresponding observed full lines. The probability is over
the product of the two actual iid laws, conditional on the fixed input and
the already established restricted game. -/
namespace Paper01.EmpiricalStep
open Finset SamplingHit SamplingNet SamplingWeights
open Paper01.Upper.DenseTransfer Paper01.Upper.IntervalSolver Paper01.Upper.ZeroError
open scoped BigOperators Classical

private theorem paired_failure {X Y : Type*} [Fintype X] [Fintype Y]
    (p : X → ℝ) (q : Y → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y)
    (pt : ∑ x, p x = 1) (qt : ∑ y, q y = 1) (S : Finset X) (T : Finset Y)
    (bad : Finset (X × Y)) (incl : ∀ w ∈ bad, w.1 ∈ S ∨ w.2 ∈ T) :
    ∑ w ∈ bad, p w.1 * q w.2 ≤ (∑ x ∈ S, p x) + ∑ y ∈ T, q y := by
  classical
  have ind (w : X × Y) :
      (if w ∈ bad then p w.1 * q w.2 else 0) ≤
       (if w.1 ∈ S then p w.1 else 0)*q w.2 + p w.1*(if w.2 ∈ T then q w.2 else 0) := by
    have hinc := incl w
    have hprod := mul_nonneg (hp w.1) (hq w.2)
    by_cases h : w ∈ bad <;> by_cases hl : w.1 ∈ S <;> by_cases hr : w.2 ∈ T <;>
      simp_all
  have pu : (∑ x, if x ∈ S then p x else 0) = ∑ x ∈ S, p x := by
    rw [← sum_filter]; simp
  have qu : (∑ y, if y ∈ T then q y else 0) = ∑ y ∈ T, q y := by
    rw [← sum_filter]; simp
  calc
    _ = ∑ w, if w ∈ bad then p w.1 * q w.2 else 0 := by rw [← sum_filter]; simp
    _ ≤ ∑ w : X × Y, ((if w.1 ∈ S then p w.1 else 0)*q w.2 +
        p w.1*(if w.2 ∈ T then q w.2 else 0)) := sum_le_sum fun w _ => ind w
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp_rw [sum_add_distrib, ← mul_sum, qt, mul_one, qu]
      rw [pu, ← sum_mul, pt, one_mul]

variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] [DecidableEq I]

/-- The two accuracy requirements from the successful trace, with the
empirical dual vector and the row estimates constructed from the batch. -/
def Accurate {k : ℕ} (hk : 0 < k) (A M : I → J → ℝ)
    (x : Mix I) (y : Mix J) (δ : ℝ) (ω : (Fin k → I) × (Fin k → J)) : Prop :=
  (∀ j, |mean x (fun i => M i j) - mean (empiricalMix hk ω.1) (fun i => M i j)| ≤ δ) ∧
  (∀ i, |empirical (A i) ω.2 - mean y (A i)| ≤ δ)

/-- Local success probability for the *actual* filled matrix at this state
and queries issued by the algorithm. Rows in the empirical strategy's support
are precisely among the rows read in this batch. -/
theorem dual_and_estimates {k : ℕ} (hk : 0 < k) (A : I → J → ℝ)
    (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1) (known : Set I) (cols : Set J)
    (x : Mix I) (y : Mix J) (δ ξ : ℝ) (hδ : 0 ≤ δ) (hξ : 0 < ξ)
    (budgetI : Real.log (2*(Fintype.card I:ℝ)/ξ) ≤ 2*k*δ^2)
    (budgetJ : Real.log (2*(Fintype.card J:ℝ)/ξ) ≤ 2*k*δ^2) :
    ∑ ω ∈ univ.filter (fun ω => ¬Accurate hk A (filled A known cols) x y δ ω),
      drawWeight x.val ω.1 * drawWeight y.val ω.2 ≤ 2*ξ := by
  classical
  let M := filled A known cols
  let f (j : J) (i : I) := M i j
  let R := univ.filter (fun w : Fin k → I => ∃ j, δ ≤ |empirical (f j) w - mean x (f j)|)
  let C := univ.filter (fun w : Fin k → J => ∃ i, δ ≤ |empirical (A i) w - mean y (A i)|)
  have munit (j : J) (i : I) : f j i ∈ Set.Icc (0:ℝ) (0+1) := by
    dsimp [f, M, filled]
    split <;> simp [hA i j]
  have row_bound : ∑ w ∈ R, drawWeight x.val w ≤ ξ :=
    finite_weight_tail x.val x.property.1 x.property.2 f 0 1 δ ξ zero_lt_one hδ hξ munit hk (by simpa using budgetJ)
  have col_bound : ∑ w ∈ C, drawWeight y.val w ≤ ξ :=
    finite_weight_tail y.val y.property.1 y.property.2 A 0 1 δ ξ zero_lt_one hδ hξ
      (fun i j => by simpa using hA i j) hk (by simpa using budgetI)
  have hb := paired_failure (drawWeight x.val) (drawWeight y.val)
    (fun w => prod_nonneg (fun i _ => x.property.1 (w i)))
    (fun w => prod_nonneg (fun i _ => y.property.1 (w i)))
    (drawWeight_total _ x.property.2 k) (drawWeight_total _ y.property.2 k) R C
    (univ.filter (fun ω => ¬ Accurate hk A M x y δ ω)) (by
      intro ω hω
      obtain hbad := (mem_filter.mp hω).2
      by_contra! h
      apply hbad
      constructor
      · intro j
        rw [empirical_mean, abs_sub_comm]
        apply le_of_lt
        by_contra! hz
        exact h.1 (mem_filter.mpr ⟨mem_univ _, j, hz⟩)
      · intro i
        apply le_of_lt
        by_contra! hz
        exact h.2 (mem_filter.mpr ⟨mem_univ _, i, hz⟩))
  exact hb.trans (by linarith)

#print axioms dual_and_estimates
end Paper01.EmpiricalStep
