import CurveBudgetOptimal
import CurveBudgetOptimalLift

/-! Transfer uniform upper and lower bounds to the minimum batch count.
The constructive caps are common to all tasks; the minima may differ. -/
namespace Paper01.CurveBudgetOptimal
open Filter MeasureTheory BinaryReduction.WholeWindow
noncomputable section
universe u

theorem feasible_of_pathwise {n R q : ℕ} [NeZero n] {D : InputClass} {t : Task}
    {s Q : ℝ} (h : Pathwise.{u} n D t s R q) (cheap : (q:ℝ) ≤ Q) :
    R ∈ horizons.{u} n D t s Q := by
  obtain ⟨Ω,m,μ,p,run⟩ := h
  let := m
  exact ⟨Ω,m,μ,p,relax run.hasAlgorithm cheap⟩

/-- An enlarged budget can use a minimizer for a smaller feasible budget.
Outside the theorem's budget window, feasibility is kept explicit. -/
theorem larger_budget {n : ℕ} [NeZero n] {D : InputClass} {t : Task}
    {s q Q : ℝ} (small : (horizons.{u} n D t s q).Nonempty) (le : q ≤ Q) :
    optimal.{u} n D t s Q ≤ optimal.{u} n D t s q := by
  obtain ⟨Ω,m,μ,p,run⟩ := (minimum small).1
  let := m
  apply Nat.sInf_le (s:=horizons.{u} n D t s Q)
  exact ⟨Ω,m,μ,p,relax run le⟩

/-- At each dimension and budget, a deterministic charge cap applies to
every path. The competing optima allow an expected charge cap. -/
def Bounds (K : ℝ) (n : ℕ) [NeZero n] (Q : ℝ) : Prop :=
  let s := 1/Real.log (n:ℝ)
  let x := Real.log (n:ℝ)
  let f := Real.log (Q/n)
  ∃ R q : ℕ, (R:ℝ) ≤ K*(x/Real.sqrt f) ∧ (q:ℝ) ≤ Q ∧
    ∀ (D : InputClass) (t : Task),
      Pathwise.{u} n D t s R q ∧
      IsLeast (horizons.{u} n D t s Q) (optimal.{u} n D t s Q) ∧
      x/(32*Real.sqrt f) < (optimal.{u} n D t s Q : ℝ) ∧
      (optimal.{u} n D t s Q : ℝ) ≤ K*(x/Real.sqrt f)

theorem bounds_of {K : ℝ}
    (upper : ∀ᶠ n : ℕ in atTop, ∀ f : ℝ,
      4*Real.log (Real.log n) ≤ f → f ≤ Real.log n →
      ∃ R q : ℕ, (∀ [NeZero n] (D : InputClass) (t : Task),
        Pathwise.{0} n D t (1/Real.log n) R q) ∧
        (R:ℝ) ≤ K*(Real.log n/Real.sqrt f) ∧ (q:ℝ) ≤ n*Real.exp f)
    (lower : ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (Q : ℝ), (n:ℝ)*(Real.log n)^4 ≤ Q →
      Q ≤ (n:ℝ)^2/(1000*(Real.log n)^2) →
      ∀ (D : InputClass) (t : Task) (R : ℕ), R ∈ horizons.{u} n D t (1/Real.log n) Q →
        Real.log n/(32*Real.sqrt (Real.log (Q/n))) < R) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (Q : ℝ), (n:ℝ)*(Real.log n)^4 ≤ Q →
      Q ≤ (n:ℝ)^2/(1000*(Real.log n)^2) → Bounds.{u} K n Q := by
  let P (n R q : ℕ) := ∀ [NeZero n] (D : InputClass) (t : Task),
    Pathwise.{0} n D t (1/Real.log n) R q
  filter_upwards [at_budget (P:=P) upper,lower] with n cap low
  intro _ Q hlow hhigh
  obtain ⟨R,q,witness,time,paid⟩ := cap Q hlow hhigh
  refine ⟨R,q,time,paid,?_⟩
  intro D t
  have hard := lift_pathwise.{u} (witness D t)
  have feasible := feasible_of_pathwise hard paid
  have attained := minimum ⟨R,feasible⟩
  have delay := low Q hlow hhigh D t _ attained.1
  exact ⟨hard,attained,delay,(Nat.cast_le.mpr (attained.2 feasible)).trans time⟩

#print axioms feasible_of_pathwise
#print axioms larger_budget
#print axioms bounds_of
end
end Paper01.CurveBudgetOptimal
