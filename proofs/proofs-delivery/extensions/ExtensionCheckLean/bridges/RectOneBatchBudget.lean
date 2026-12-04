import RectOneBatchOriginal
import RectOneBatchUpper

/-! One-batch minimax expected charges in Appendix K.3. An algorithm is shared
by every input satisfying its promise; stopping before the batch is allowed.
One physical cell is charged once, regardless of repetitions in the batch. -/
namespace Paper01.ExtensionCheck.RectOneBatchBudget
open Adaptive Upper.IntervalSolver MeasureTheory ProbabilityTheory
open RectOneBatchOriginal (Cell Matrix addresses record)
noncomputable section

inductive Task | value | strategy | joint
inductive Promise | binary | bounded

def Promise.Allows {m n : ℕ} (D : Promise) (A : Matrix m n) : Prop :=
  match D with
  | .binary => ∀ i j, A i j = 0 ∨ A i j = 1
  | .bounded => ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1

theorem binary_allowed {m n : ℕ} (D : Promise) (A : Matrix m n)
    (h : ∀ i j, A i j = 0 ∨ A i j = 1) : D.Allows A := by
  cases D with
  | binary => exact h
  | bounded =>
    intro i j
    rcases h i j with h0 | h1
    · simp [h0]
    · simp [h1]

structure Report (m n : ℕ) where
  value : ℝ
  row : Mix (Fin m)
  col : Mix (Fin n)

def Good {m n : ℕ} [NeZero m] [NeZero n] (T : Task) (A : Matrix m n) (s : ℝ)
    (r : Report m n) : Prop :=
  let R := fun i j => (A i j : ℝ)
  let V := |r.value - gameValue R| ≤ s/2
  let G := fullGap R r.row r.col ≤ s
  match T with
  | .value => V
  | .strategy => G
  | .joint => V ∧ G

def event {Ω : Type*} {m n : ℕ} [NeZero m] [NeZero n] (T : Task) (A : Matrix m n) (s : ℝ)
    (ask : Ω → Rule (Cell m n) ℚ) (out : Ω → Transcript (Cell m n) ℚ → Report m n)
    (t : ℕ) : Set Ω := {w | Good T A s (out w (record (ask w) A t))}

def cost {Ω : Type*} {m n : ℕ} (ask : Ω → Rule (Cell m n) ℚ) (t : ℕ) (w : Ω) : ℝ :=
  ((addresses (ask w) t).toFinset.card : ℝ)

/-- Only the chosen task's success event must be measurable. -/
def Feasible (D : Promise) (T : Task) (m n : ℕ) [NeZero m] [NeZero n] (p s Q : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω), IsProbabilityMeasure μ ∧
  ∃ (ask : Ω → Rule (Cell m n) ℚ) (out : Ω → Transcript (Cell m n) ℚ → Report m n) (t : ℕ),
    t ≤ 1 ∧ Integrable (cost ask t) μ ∧ (∫ w, cost ask t w ∂μ) ≤ Q ∧
    ∀ A, D.Allows A →
      MeasurableSet (event T A s ask out t) ∧ p ≤ μ.real (event T A s ask out t)

def budgets (D : Promise) (T : Task) (m n : ℕ) [NeZero m] [NeZero n] (p s : ℝ) : Set ℝ :=
  {Q | Feasible D T m n p s Q}

def optimum (D : Promise) (T : Task) (m n : ℕ) [NeZero m] [NeZero n] (p s : ℝ) : ℝ :=
  sInf (budgets D T m n p s)

theorem budget_nonneg {D : Promise} {T : Task} {m n : ℕ} [NeZero m] [NeZero n]
    {p s Q : ℝ} (h : Feasible D T m n p s Q) : 0 ≤ Q := by
  obtain ⟨Ω, ms, μ, _, ask, _, t, _, _, hq, _⟩ := h
  exact (integral_nonneg (fun w => (Nat.cast_nonneg (α := ℝ) _ : 0 ≤ cost ask t w))).trans hq

theorem bdd_below (D : Promise) (T : Task) (m n : ℕ) [NeZero m] [NeZero n] (p s : ℝ) :
    BddBelow (budgets D T m n p s) :=
  ⟨0, fun _ h => budget_nonneg h⟩

/-- The Bernoulli full-read algorithm witnesses feasibility at exactly p times
the area, with the same rule and decoder for both promises and all three tasks. -/
theorem full_read (D : Promise) (T : Task) (m n : ℕ) [NeZero m] [NeZero n]
    (p : unitInterval) (s : ℝ) (hs : 0 ≤ s) :
    Feasible D T m n p s ((p:ℝ)*((m:ℝ)*n)) := by
  let ask := @RectOneBatchUpper.ask (Fin m) (Fin n) _ _
  let out (_ : Bool) (h : Transcript (Cell m n) ℚ) : Report m n :=
    let r := RectOneBatchUpper.output h
    ⟨midpoint r, r.row, r.col⟩
  let μ := bernoulliMeasure true false p
  refine ⟨Bool, inferInstance, μ, inferInstance, ask, out, 1, le_rfl,
    integrable_bernoulliMeasure _ _ _ _, ?_, ?_⟩
  · have eq : (∫ w, cost ask 1 w ∂μ) = p*((m:ℝ)*n) := by
      dsimp [μ]
      rw [integral_bernoulliMeasure]
      simp [cost, addresses, ask, RectOneBatchUpper.ask, Fintype.card_prod]
    exact eq.le
  · intro A _
    refine ⟨MeasurableSet.of_discrete, ?_⟩
    have success := (RectOneBatchUpper.one_batch p s hs A).2.1
    refine success.trans (measureReal_mono ?_ (measure_ne_top _ _))
    intro w hw
    change RectOneBatchUpper.joint A s (RectOneBatchUpper.record A w) at hw
    cases T with
    | value => exact hw.1
    | strategy => exact hw.2
    | joint => exact hw

theorem optimum_le (D : Promise) (T : Task) (m n : ℕ) [NeZero m] [NeZero n]
    (p : unitInterval) (s : ℝ) (hs : 0 ≤ s) :
    optimum D T m n p s ≤ (p:ℝ)*((m:ℝ)*n) :=
  csInf_le (bdd_below D T m n p s) (full_read D T m n p s hs)

#print axioms full_read
#print axioms optimum_le
end
end Paper01.ExtensionCheck.RectOneBatchBudget
