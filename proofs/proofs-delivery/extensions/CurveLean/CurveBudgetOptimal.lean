import DiagAlgorithm

/-! The batch optimum of a single finite-dimensional task uses the original
public-history rules and a worst-input expected query budget. The tape law
can be chosen separately at each dimension and budget. -/
namespace Paper01.CurveBudgetOptimal
open Filter MeasureTheory BinaryReduction.WholeWindow
noncomputable section
universe u

/-- The rule and its decoder use the same private tape on every input. -/
def horizons (n : ℕ) [NeZero n] (D : InputClass) (t : Task) (s Q : ℝ) : Set ℕ :=
  {R | ∃ (Ω : Type u) (m : MeasurableSpace Ω), letI := m
    ∃ μ : Measure Ω, IsProbabilityMeasure μ ∧
      HasAlgorithm (n:=n) μ D t s R Q}

/-- In the range of the budget theorem the infimum is attained. -/
def optimal (n : ℕ) [NeZero n] (D : InputClass) (t : Task) (s Q : ℝ) : ℕ :=
  sInf (horizons.{u} n D t s Q)

theorem minimum {n : ℕ} [NeZero n] {D : InputClass} {t : Task} {s Q : ℝ}
    (h : (horizons.{u} n D t s Q).Nonempty) :
    IsLeast (horizons.{u} n D t s Q) (optimal.{u} n D t s Q) :=
  ⟨Nat.sInf_mem h, fun _ => Nat.sInf_le⟩

theorem relax {n R : ℕ} [NeZero n] {D : InputClass} {t : Task} {s q Q : ℝ}
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    (h : HasAlgorithm (n:=n) μ D t s R q) (le : q ≤ Q) :
    HasAlgorithm (n:=n) μ D t s R Q := by
  obtain ⟨ask,out,ok⟩ := h
  refine ⟨ask,out,?_⟩
  intro A hA
  obtain ⟨mc,ic,ec,mw,win⟩ := ok A hA
  exact ⟨mc,ic,ec.trans le,mw,win⟩

/-- For a real query budget in the paper's window, the logarithmic
parameter is defined on a positive ratio and reconstructs the exact budget. -/
theorem parameter {n : ℕ} [NeZero n] {Q : ℝ} (hx : 1 ≤ Real.log n)
    (low : (n:ℝ)*(Real.log n)^4 ≤ Q)
    (high : Q ≤ (n:ℝ)^2/(1000*(Real.log n)^2)) :
    4*Real.log (Real.log n) ≤ Real.log (Q/n) ∧
      Real.log (Q/n) ≤ Real.log n ∧ (n:ℝ)*Real.exp (Real.log (Q/n)) = Q := by
  let x := Real.log (n:ℝ)
  change 1 ≤ x at hx
  change (n:ℝ)*x^4 ≤ Q at low
  change Q ≤ (n:ℝ)^2/(1000*x^2) at high
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have xp : 0 < x := by linarith only [hx]
  have lower : x^4 ≤ Q/n := (le_div_iff₀ np).2 (by simpa only [mul_comm] using low)
  have ratpos : 0 < Q/n := (pow_pos xp 4).trans_le lower
  have top : Q ≤ (n:ℝ)^2 := high.trans (div_le_self (sq_nonneg _) (by nlinarith only [hx,sq_nonneg (x-1)]))
  refine ⟨?_, Real.log_le_log ratpos ((div_le_iff₀ np).2 (by simpa only [pow_two] using top)),?_⟩
  · simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (pow_pos xp 4) lower
  · rw [Real.exp_log ratpos, mul_div_cancel₀ Q np.ne']

/-- Uniform reparametrization of a family of constructive caps.
In particular, a nonintegral budget does not round up to a new paid cell. -/
theorem at_budget {P : ℕ → ℕ → ℕ → Prop} {K : ℝ}
    (upper : ∀ᶠ n : ℕ in atTop, ∀ f : ℝ, 4*Real.log (Real.log n) ≤ f →
      f ≤ Real.log n → ∃ R q : ℕ, P n R q ∧
        (R:ℝ) ≤ K*(Real.log n/Real.sqrt f) ∧ (q:ℝ) ≤ n*Real.exp f) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (Q : ℝ), (n:ℝ)*(Real.log n)^4 ≤ Q →
      Q ≤ (n:ℝ)^2/(1000*(Real.log n)^2) →
      ∃ R q : ℕ, P n R q ∧ (R:ℝ) ≤ K*(Real.log n/Real.sqrt (Real.log (Q/n))) ∧
        (q:ℝ) ≤ Q := by
  have lim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [lim.eventually_ge_atTop (1:ℝ),upper] with n hx up
  intro _ Q lo hi
  obtain ⟨left,right,back⟩ := parameter hx lo hi
  obtain ⟨R,q,run,clock,paid⟩ := up (Real.log (Q/n)) left right
  exact ⟨R,q,run,clock,paid.trans_eq back⟩

#print axioms minimum
#print axioms relax
#print axioms parameter
#print axioms at_budget
end
end Paper01.CurveBudgetOptimal
