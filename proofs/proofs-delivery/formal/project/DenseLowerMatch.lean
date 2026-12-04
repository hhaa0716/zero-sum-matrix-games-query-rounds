import SparseMatching

/-! Comparing all-matrix and sparse tasks under the same success and
expectation quantifiers. A single logarithm in the basic dense algorithm's
cost is absorbed into a subquadratic budget at each fixed precision. -/
namespace Paper01.Upper.DenseLowerMatch
open MeasureTheory Filter HiddenPath.RoundBound HiddenPath.Search
open Paper01.Adaptive Paper01.PathCollision Paper01.ValueQueryModel
open IntervalSolver SparseMatching

universe u

theorem basic_budget_subquadratic (q : ℕ → ℝ) {C : ℝ} (hC : 0 < C)
    (budget : ∀ᶠ n : ℕ in atTop, q n ≤ C*((n:ℝ)^(3/2:ℝ)*Real.log (2*n))) :
    Subquadratic q := by
  apply BudgetMatch.fixed_precision_subquadratic (a := 1/2) (b := 2) (C := C)
    (by norm_num) (by norm_num) hC
  filter_upwards [budget, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (Real.exp 1)]
    with n bound hn
  have hn0 : 0 < (n:ℝ) := (Real.exp_pos _).trans_le hn
  have high : Real.exp 1 ≤ 2*(n:ℝ) := by linarith
  have hlog : 1 ≤ Real.log (2*(n:ℝ)) := (Real.le_log_iff_exp_le (by positivity)).mpr high
  have sq : Real.log (2*(n:ℝ)) ≤ Real.log (2*(n:ℝ))^2 := by nlinarith [sq_nonneg (Real.log (2*(n:ℝ))-1)]
  rw [show (1:ℝ)+1/2=3/2 by norm_num]
  rw [← mul_assoc] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left sq (by positivity))

def AllSearch {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    (B : ℕ) (s : ℝ) (q : ℕ → ℝ) : Prop :=
  ∀ n, 0<n → ∃ (ask : Ω n → Rule (Cell n) ℚ) (row col : Ω n → RowOutput n),
    ∀ A, (∀ i j, A i j ∈ Set.Icc (0:ℚ) 1) →
      Performance (μ n) ask B A (q n) {w | OrdinaryNash (fun i j => (A i j:ℝ))
        (row w (observe ask B A w)) (col w (observe ask B A w)) s}

def AllValue {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    (B : ℕ) (s : ℝ) (q : ℕ → ℝ) : Prop :=
  ∀ n, 0<n → ∃ (ask : Ω n → Rule (Cell n) ℚ) (out : Ω n → Transcript (Cell n) ℚ → ℝ),
    ∀ A, (∀ i j, A i j ∈ Set.Icc (0:ℚ) 1) →
      Performance (μ n) ask B A (q n) {w |
        |out w (observe ask B A w) - gameValue (fun i j => (A i j:ℝ))| ≤ s}

def AllNecessary (s b : ℝ) : Prop :=
  ∀ {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] (B : ℕ) (q : ℕ → ℝ),
    Subquadratic q → (∀ n, 0 ≤ q n) → (AllSearch μ B s q ∨ AllValue μ B s q) → b < (B:ℝ)

theorem all_necessary (s : ℝ) (hs : 0<s) (hsmall : s ≤ 1/64) :
    AllNecessary.{u} s (1/(4*Real.sqrt s)) := by
  intro Ω space μ prob B q budget hq alternatives
  apply lower_for_original_class 2 (by decide) s hs hsmall μ B q budget hq
  rcases alternatives with search | value
  · left
    intro n hn
    obtain ⟨ask,row,col,works⟩ := search n hn
    exact ⟨ask,row,col,fun A ⟨p⟩ => works A p.in_unit⟩
  · right
    intro n hn
    obtain ⟨ask,out,works⟩ := value n hn
    exact ⟨ask,out,fun A ⟨p⟩ => works A p.in_unit⟩

#print axioms basic_budget_subquadratic
#print axioms all_necessary
end Paper01.Upper.DenseLowerMatch
