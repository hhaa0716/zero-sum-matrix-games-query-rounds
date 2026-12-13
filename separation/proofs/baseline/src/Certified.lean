import WindowLower

/-! Constructive side of the sandwich. All decisions are measurable even
off path. The budget holds on every tape. The lower bound in WindowLower
applies to the larger class with expected cost and measurable performance. -/
namespace Unified
open Paper01 BinaryReduction MeasureTheory WholeWindow Filter FirstReadNormalForm
open Paper01.Adaptive Paper01.PathCollision Paper01.ValueQueryModel
noncomputable section

def PathSolves (D : InputClass) (t : WholeWindow.Task) (s : ℝ) (R : ℕ) (q : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, ∀ [NeZero n], ∃ (Ω : Type) (space : MeasurableSpace Ω),
    letI := space
    ∃ μ : Measure Ω, IsProbabilityMeasure μ ∧
    ∃ (ask : Ω → Rule (Cell n) ℚ) (out : Ω → Transcript (Cell n) ℚ → Output t n),
    (∀ u h (p : List (Cell n) → Prop), MeasurableSet {w | p (ask w u h)}) ∧
    (∀ h (p : Output t n → Prop), MeasurableSet {w | p (out w h)}) ∧
    ∀ A : MatrixInput n, Allowed D A →
      let cost := fun w => (addresses (observe ask R A w)).card
      let wins := {w | Good A s t (out w (observe ask R A w))}
      Measurable cost ∧ (∀ w, (cost w : ℝ) ≤ q n) ∧
      MeasurableSet wins ∧ (2/3:ℝ) ≤ μ.real wins

def PathFeasible (D : InputClass) (t : WholeWindow.Task) (a s : ℝ) (R : ℕ) : Prop :=
  ∃ q : ℕ → ℝ, FrontBudget.ExponentBudget a q ∧ PathSolves D t s R q

def PathLog (D : InputClass) (t : WholeWindow.Task) (s : ℝ) (R : ℕ) : Prop :=
  ∃ q : ℕ → ℝ, TightWholeWindow.SingleLogBudget q ∧ PathSolves D t s R q

variable {D : InputClass} {t : WholeWindow.Task} {s a : ℝ} {R : ℕ}

theorem PathSolves.forget {q : ℕ → ℝ} (h : PathSolves D t s R q) : Solves D t s R q := by
  intro n hn
  obtain ⟨Ω,m,μ,hp,ask,out,_,_,ok⟩ := h n
  let := m
  let := hp
  refine ⟨Ω,m,μ,hp,ask,out,?_⟩
  intro A hA
  obtain ⟨meas,bnd,mw,win⟩ := ok A hA
  let c := fun w => (addresses (observe ask R A w)).card
  have I : Integrable (fun w => (c w:ℝ)) μ := by
    apply Integrable.of_bound ((measurable_of_countable (fun z : ℕ => (z:ℝ))).comp
      meas).aestronglyMeasurable (q n)
    apply Filter.Eventually.of_forall
    intro w
    rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
    exact bnd w
  refine ⟨meas,I,?_,mw,win⟩
  calc
    _ ≤ ∫ _ : Ω, q n ∂μ := integral_mono I (integrable_const _) bnd
    _ = q n := by simp

theorem PathFeasible.forget (h : PathFeasible D t a s R) : Feasible D t a s R := by
  obtain ⟨q,budget,run⟩ := h
  exact ⟨q,budget,run.forget⟩

theorem PathLog.forget (h : PathLog D t s R) : SingleLog D t s R := by
  obtain ⟨q,budget,run⟩ := h
  exact ⟨q,budget,run.forget⟩

#print axioms PathSolves.forget
end
end Unified

