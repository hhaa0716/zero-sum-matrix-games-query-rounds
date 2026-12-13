import M5TheoremOne
import R5Models
namespace Review.Manuscript
open Paper01 Paper01.Adaptive Paper01.PathCollision Paper01.FirstReadNormalForm
open Paper01.ValueQueryModel Paper01.Upper.IntervalSolver Paper01.Upper.OutputMatch
open BinaryReduction.WholeWindow MeasureTheory Bandit Filter Real Complexity
open scoped Classical
noncomputable section
variable {n : ℕ} {D : InputClass} {s Q : ℝ} {t : BinaryReduction.WholeWindow.Task}
variable {Ω : Type}

open RoundBudget
variable [NeZero n]

def capped (n : ℕ) [NeZero n] (D : InputClass) (t : BinaryReduction.WholeWindow.Task)
    (s Q : ℝ) (R : ℕ) :=
  ∃ (Ω : Type) (m : MeasurableSpace Ω), letI := m
  ∃ (μ : Measure Ω), IsProbabilityMeasure μ ∧
  ∃ (ask : Ω → Rule (Cell n) ℚ) (out : Ω → History n → Output t n),
    (∀ j r (p : List (Cell n) → Prop), MeasurableSet {w | p (ask w j r)}) ∧
    (∀ r, named t (fun w => out w r)) ∧
    ∀ A, Allowed D A →
      let tr := fun w => observe ask R A w
      let c := fun w => (addresses (tr w)).card
      let success := {w | Good A s t (out w (tr w))}
      Measurable c ∧ Integrable (fun w => (c w:ℝ)) μ ∧ (∫ w, (c w:ℝ) ∂μ) ≤ Q ∧
      MeasurableSet success ∧ 2/3 ≤ μ.real success

omit [NeZero n] in
theorem nameable [MeasurableSpace Ω] (f : Ω → Output t n)
    (h : ∀ p : Output t n → Prop, MeasurableSet {w | p (f w)}) : named t f := by
  have m (u : Output t n → ℝ) : Measurable (fun w => u (f w)) :=
    fun S _ => h (fun y => u y ∈ S)
  cases t
  · exact m (fun x => x)
  · exact fun i => ⟨m (fun x => (upperModelStrategy x.1).val i),
      m (fun x => (upperModelStrategy x.2).val i)⟩
  · exact ⟨m (fun x => x.1),fun i => ⟨m (fun x => (upperModelStrategy x.2.1).val i),
      m (fun x => (upperModelStrategy x.2.2).val i)⟩⟩

theorem models : Models n D t s Q (capped n D t s Q) := by
  intro R
  constructor
  · rintro ⟨Ω,m,μ,hp,ask,out,ma,mo,ok⟩
    let := m
    let := hp
    refine ⟨Ω,m,μ,hp,ask,out,ma,fun r => nameable _ (mo r),?_⟩
    intro A hA
    obtain ⟨meas,bnd,mw,win⟩ := ok A hA
    let c := fun w => (addresses (observe ask R A w)).card
    have I : Integrable (fun w => (c w:ℝ)) μ := by
      apply Integrable.of_bound ((measurable_of_countable (fun z : ℕ => (z:ℝ))).comp
        meas).aestronglyMeasurable Q
      apply Filter.Eventually.of_forall
      intro w
      rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
      exact bnd w
    refine ⟨meas,I,?_,mw,win⟩
    calc
      _ ≤ ∫ _ : Ω, Q ∂μ := integral_mono I (integrable_const _) bnd
      _ = Q := by simp
  · rintro ⟨Ω,m,μ,hp,ask,out,_,_,ok⟩
    exact ⟨Ω,m,μ,hp,ask,out,ok⟩

def rounds (n : ℕ) [NeZero n] (D : InputClass) (t : BinaryReduction.WholeWindow.Task)
    (s Q : ℝ) := Unified.opt (capped n D t s Q)

theorem theoremC :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (D : InputClass)
      (t : BinaryReduction.WholeWindow.Task) (s q : ℝ),
      2*log (log n)/log n ≤ s → s < 1/2 → C*threshold n t s ≤ q → q ≤ (n:ℝ)*s^2/1000 →
      let r := rounds n D t s (n*q)
      IsLeast {i | capped n D t s (n*q) i} r ∧ timeBound n s q ≤ 24576*r ∧
        (r:ℝ) ≤ C*timeBound n s q := by
  obtain ⟨C,hC,ok⟩ := theoremC_models
  refine ⟨C,hC,?_⟩
  filter_upwards [ok] with n h
  intro _ D t s q hl hu hq hq'
  exact h D t s q hl hu hq hq' _ models

theorem theorem13 (hs : 0<s) (hs1 : s<1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (D : InputClass) (Q : ℝ),
      C*n ≤ Q → Q ≤ (n:ℝ)^2 →
      let r := rounds n D .value s Q
      IsLeast {i | capped n D .value s Q i} r ∧
        (depth n (Q/n):ℝ)/22 ≤ r ∧ (r:ℝ) ≤ C*(depth n (Q/n):ℝ) := by
  obtain ⟨C,hC,ok⟩ := theorem13_models hs hs1
  refine ⟨C,hC,?_⟩
  filter_upwards [ok] with n h
  intro _ D Q hl hu
  exact h D Q hl hu _ models

#print axioms models
#print axioms theorem13
#print axioms theoremC
end
end Review.Manuscript

