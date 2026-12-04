import CurveBudgetOptimalBounds
import CurveBudgetOptimalLower
import CurveBudgetOptimalExamples
import CurveAllUpper

/-! The complete real-budget law of Appendix F.7, at s = 1/log n.
Both constants precede the dimension, budget, input class and task. -/
namespace Paper01.CurveBudgetOptimal
open Filter BinaryReduction.WholeWindow
noncomputable section
universe u

/-- The stated closed budget interval has positive length for every
sufficiently large dimension. -/
theorem window_nonempty :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)*(Real.log n)^4 < (n:ℝ)^2/(1000*(Real.log n)^2) := by
  have lim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have growth := ((Real.tendsto_exp_div_pow_atTop 6).comp lim).eventually_gt_atTop (1000:ℝ)
  filter_upwards [growth,lim.eventually_gt_atTop (0:ℝ),eventually_ge_atTop (1:ℕ)] with n h hx hn
  let x := Real.log (n:ℝ)
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  change 0 < x at hx
  change 1000 < Real.exp x/x^6 at h
  have grows := (lt_div_iff₀ (pow_pos hx 6)).1 h
  rw [show Real.exp x = (n:ℝ) from Real.exp_log np] at grows
  change (n:ℝ)*x^4 < (n:ℝ)^2/(1000*x^2)
  apply (lt_div_iff₀ (by positivity : 0 < 1000*x^2)).2
  nlinarith only [mul_lt_mul_of_pos_left grows np]

/-- Explicit deterministic resource witnesses and attained expected-cost
optima, uniformly for all real budgets in the closed interval. -/
theorem frontier :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (Q : ℝ),
      (n:ℝ)*(Real.log n)^4 ≤ Q → Q ≤ (n:ℝ)^2/(1000*(Real.log n)^2) →
      Bounds.{u} K n Q := by
  obtain ⟨K,hK,upper⟩ := CurveAllUpper.upper
  exact ⟨K,hK,bounds_of upper all_lower.{u}⟩

/-- The optimal worst-case horizon is Theta(log n / sqrt(log(Q/n))).
The upper cap also holds for a private-coin rule with pathwise query costs. -/
theorem order :
    ∃ c K : ℝ, 0<c ∧ 0<K ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (Q : ℝ),
      (n:ℝ)*(Real.log n)^4 ≤ Q → Q ≤ (n:ℝ)^2/(1000*(Real.log n)^2) →
      ∀ (D : InputClass) (t : Task),
        let x := Real.log (n:ℝ)
        let scale := x/Real.sqrt (Real.log (Q/n))
        let B := optimal.{u} n D t (1/x) Q
        c*scale ≤ (B:ℝ) ∧ (B:ℝ) ≤ K*scale ∧
          ∃ R q : ℕ, (R:ℝ) ≤ K*scale ∧ (q:ℝ) ≤ Q ∧
            Pathwise.{u} n D t (1/x) R q := by
  obtain ⟨K,hK,uniform⟩ := frontier.{u}
  refine ⟨1/32,K,by norm_num,hK,?_⟩
  filter_upwards [uniform] with n bounds
  intro _ Q lo hi D t
  obtain ⟨R,q,time,paid,witness⟩ := bounds Q lo hi
  obtain ⟨hard,_,low,up⟩ := witness D t
  refine ⟨?_,up,⟨R,q,time,paid,hard⟩⟩
  calc
    (1/32:ℝ)*(Real.log n/Real.sqrt (Real.log (Q/n))) =
        Real.log n/(32*Real.sqrt (Real.log (Q/n))) := by ring
    _ ≤ _ := low.le

/-- The three concrete budgets in F.7, simultaneously for the same
constants, dimension threshold, and either class and each task. -/
theorem concrete_budgets :
    ∃ c K : ℝ, 0<c ∧ 0<K ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (D : InputClass) (t : Task),
      let x := Real.log (n:ℝ)
      let controls (Q scale : ℝ) := c*scale ≤ (optimal.{u} n D t (1/x) Q : ℝ) ∧
        (optimal.{u} n D t (1/x) Q : ℝ) ≤ K*scale ∧
        ∃ R q : ℕ, (R:ℝ) ≤ K*scale ∧ (q:ℝ) ≤ Q ∧ Pathwise.{u} n D t (1/x) R q
      controls ((n:ℝ)*x^4) (x/(2*Real.sqrt (Real.log x))) ∧
        controls ((n:ℝ)*Real.exp (Real.sqrt x)) (x^(3/4:ℝ)) ∧
        controls ((n:ℝ)^(3/2:ℝ)) (Real.sqrt 2*Real.sqrt x) := by
  obtain ⟨c,K,hc,hK,bound⟩ := order.{u}
  refine ⟨c,K,hc,hK,?_⟩
  filter_upwards [bound,examples] with n bound instances
  intro _ D t x controls
  have specialize (Q scale : ℝ) (h : Q ∈ Set.Icc ((n:ℝ)*x^4) ((n:ℝ)^2/(1000*x^2)) ∧
      x/Real.sqrt (Real.log (Q/n)) = scale) : controls Q scale := by
    rw [← h.2]
    exact bound Q h.1.1 h.1.2 D t
  exact ⟨specialize _ _ instances.1,specialize _ _ instances.2.1,specialize _ _ instances.2.2⟩

#print axioms window_nonempty
#print axioms frontier
#print axioms order
#print axioms concrete_budgets
end
end Paper01.CurveBudgetOptimal
