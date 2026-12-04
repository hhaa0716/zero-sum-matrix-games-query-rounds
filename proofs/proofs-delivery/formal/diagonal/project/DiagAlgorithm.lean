import DiagCompose
import DiagGridProb
import WholeModel
import Mathlib.MeasureTheory.Measure.Prod

/-! Implement independently randomized coarse estimation and a refinement
selected from the first transcript in paper 01's private-coin query model. -/
namespace Paper01.DiagAlgorithm
open MeasureTheory BinaryReduction.WholeWindow Adaptive PathCollision ValueQueryModel
noncomputable section
universe u v w
variable {Ω₀ : Type u} [Fintype Ω₀] [MeasurableSpace Ω₀] [MeasurableSingletonClass Ω₀]
  {Ω₁ : Type v} [MeasurableSpace Ω₁] {K : Type w}
  {n : ℕ} [NeZero n]

/-- Pathwise entry accounting and the ordinary performance record refer
to exactly the same public-history rule and its decoder. -/
def HardAlgorithm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (D : InputClass) (task : Task) (s : ℝ) (R Q : ℕ) : Prop :=
  ∃ (ask : Ω → Rule (Cell n) ℚ) (out : Ω → Transcript (Cell n) ℚ → Output task n),
    ∀ A, Allowed D A →
      (∀ z, queryCount (observe ask R A z) ≤ Q) ∧
      Upper.SparseMatching.Performance μ ask R A Q {z | Good A s task (out z (observe ask R A z))}

theorem HardAlgorithm.hasAlgorithm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {D : InputClass} {task : Task} {s : ℝ} {R Q : ℕ}
    (h : HardAlgorithm (n:=n) μ D task s R Q) :
    HasAlgorithm (n:=n) μ D task s R Q := by
  obtain ⟨ask,out,done⟩ := h
  exact ⟨ask,out,fun A hA => (done A hA).2⟩

theorem hard_algorithm (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀]
    (μ₁ : Measure Ω₁) [IsProbabilityMeasure μ₁]
    (D : InputClass) (task : Task) (s : ℝ) (R₀ R₁ Q₀ Q₁ : ℕ)
    (coarse : Ω₀ → Rule (Cell n) ℚ) (key : Ω₀ → Transcript (Cell n) ℚ → K)
    (fine : K → Ω₁ → Rule (Cell n) ℚ)
    (output : K → Ω₁ → Transcript (Cell n) ℚ → Output task n)
    (ready : MatrixInput n → K → Prop)
    (coarsePaid : ∀ A, Allowed D A → ∀ z, queryCount (observe coarse R₀ A z) ≤ Q₀)
    (coarseGood : ∀ A, Allowed D A →
      (5/6:ℝ) ≤ μ₀.real {z | ready A (key z (observe coarse R₀ A z))})
    (finePaidMeas : ∀ A, Allowed D A → ∀ k,
      Measurable (fun z => queryCount (observe (fine k) R₁ A z)))
    (finePaid : ∀ A, Allowed D A → ∀ k z, queryCount (observe (fine k) R₁ A z) ≤ Q₁)
    (fineGoodMeas : ∀ A, Allowed D A → ∀ k,
      MeasurableSet {z | Good A s task (output k z (observe (fine k) R₁ A z))})
    (fineGood : ∀ A, Allowed D A → ∀ k, ready A k →
      (5/6:ℝ) ≤ μ₁.real {z | Good A s task (output k z (observe (fine k) R₁ A z))}) :
    HardAlgorithm (n:=n) (μ₀.prod μ₁) D task s (R₀+R₁) (Q₀+Q₁) := by
  classical
  let ask : Ω₀ × Ω₁ → Rule (Cell n) ℚ := fun z =>
    DiagCompose.join R₀ (coarse z.1) (key z.1) (fun k => fine k z.2)
  let out : Ω₀ × Ω₁ → Transcript (Cell n) ℚ → Output task n := fun z =>
    DiagCompose.decode R₁ (key z.1) (fun k => output k z.2)
  refine ⟨ask, out, ?_⟩
  intro A hA
  let chosen (z : Ω₀) := key z (observe coarse R₀ A z)
  let cost₀ (z : Ω₀) := queryCount (observe coarse R₀ A z)
  let cost₁ (k : K) (z : Ω₁) := queryCount (observe (fine k) R₁ A z)
  let correct (k : K) : Set Ω₁ := {z | Good A s task (output k z (observe (fine k) R₁ A z))}
  have cq (z : Ω₀ × Ω₁) : queryCount (observe ask (R₀+R₁) A z) =
      cost₁ (chosen z.1) z.2 + cost₀ z.1 :=
    (congrArg queryCount (DiagCompose.run_join R₀ R₁ (coarse z.1) (key z.1)
      (fun k => fine k z.2) (fun p : Cell n => A p.1 p.2))).trans (DiagCompose.paid_append ..)
  have cout (z : Ω₀ × Ω₁) : out z (observe ask (R₀+R₁) A z) =
      output (chosen z.1) z.2 (observe (fine (chosen z.1)) R₁ A z.2) :=
    DiagCompose.decode_run R₀ R₁ (coarse z.1) (key z.1) (fun k => fine k z.2)
      (fun k => output k z.2) (fun p : Cell n => A p.1 p.2)
  have cap (z : Ω₀ × Ω₁) : queryCount (observe ask (R₀+R₁) A z) ≤ Q₀+Q₁ := by
    rw [cq]
    have hc := coarsePaid A hA z.1
    have hf := finePaid A hA (chosen z.1) z.2
    change cost₁ (chosen z.1) z.2 ≤ Q₁ at hf
    change cost₀ z.1 ≤ Q₀ at hc
    omega
  have mcost : Measurable (fun z => queryCount (observe ask (R₀+R₁) A z)) := by
    simp_rw [cq]
    apply measurable_from_prod_countable_right
    intro x
    exact (finePaidMeas A hA (chosen x)).add_const (cost₀ x)
  let E : Set Ω₀ := {x | ready A (chosen x)}
  let W : Set (Ω₀ × Ω₁) := {z | Good A s task (out z (observe ask (R₀+R₁) A z))}
  have eqW : W = {z : Ω₀ × Ω₁ | z.2 ∈ correct (chosen z.1)} := by
    ext z
    change Good A s task (out z (observe ask (R₀+R₁) A z)) ↔ _
    rw [cout]
    rfl
  have mw : MeasurableSet W := by
    rw [eqW]
    exact DiagGridProb.selected_measurable id (fun i => (Set.toFinite _).measurableSet)
      (fun x => correct (chosen x)) (fun x => fineGoodMeas A hA _)
  have hW := DiagGridProb.finite_coarse μ₀ μ₁ E (fun x => correct (chosen x)) W
    (fun x _ => fineGoodMeas A hA _) (p:=1/6) (q:=1/6) (by norm_num)
    (by norm_num; exact coarseGood A hA)
    (fun x hx => by norm_num; exact fineGood A hA (chosen x) hx)
    (fun x _ y hy => by rw [eqW]; exact hy)
  let μ := μ₀.prod μ₁
  have integrable : Integrable (fun z => (queryCount (observe ask (R₀+R₁) A z):ℝ)) μ := by
    apply Integrable.of_bound ((measurable_of_countable (fun m : ℕ => (m:ℝ))).comp
      mcost).aestronglyMeasurable ((Q₀+Q₁:ℕ):ℝ)
    apply Filter.Eventually.of_forall
    intro z
    rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (cap z)
  refine ⟨cap, mcost, integrable, ?_, mw, ?_⟩
  · calc
      _ ≤ ∫ _ : Ω₀ × Ω₁, ((Q₀+Q₁:ℕ):ℝ) ∂μ := integral_mono integrable (integrable_const _)
          (fun z => by exact Nat.cast_le.mpr (cap z))
      _ = _ := by simp [μ]
  · linarith only [hW]

theorem algorithm (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀]
    (μ₁ : Measure Ω₁) [IsProbabilityMeasure μ₁]
    (D : InputClass) (task : Task) (s : ℝ) (R₀ R₁ Q₀ Q₁ : ℕ)
    (coarse : Ω₀ → Rule (Cell n) ℚ) (key : Ω₀ → Transcript (Cell n) ℚ → K)
    (fine : K → Ω₁ → Rule (Cell n) ℚ)
    (output : K → Ω₁ → Transcript (Cell n) ℚ → Output task n)
    (ready : MatrixInput n → K → Prop)
    (coarsePaid : ∀ A, Allowed D A → ∀ z, queryCount (observe coarse R₀ A z) ≤ Q₀)
    (coarseGood : ∀ A, Allowed D A →
      (5/6:ℝ) ≤ μ₀.real {z | ready A (key z (observe coarse R₀ A z))})
    (finePaidMeas : ∀ A, Allowed D A → ∀ k,
      Measurable (fun z => queryCount (observe (fine k) R₁ A z)))
    (finePaid : ∀ A, Allowed D A → ∀ k z, queryCount (observe (fine k) R₁ A z) ≤ Q₁)
    (fineGoodMeas : ∀ A, Allowed D A → ∀ k,
      MeasurableSet {z | Good A s task (output k z (observe (fine k) R₁ A z))})
    (fineGood : ∀ A, Allowed D A → ∀ k, ready A k →
      (5/6:ℝ) ≤ μ₁.real {z | Good A s task (output k z (observe (fine k) R₁ A z))}) :
    HasAlgorithm (n:=n) (μ₀.prod μ₁) D task s (R₀+R₁) ((Q₀+Q₁:ℕ):ℝ) :=
  (hard_algorithm μ₀ μ₁ D task s R₀ R₁ Q₀ Q₁ coarse key fine output ready
    coarsePaid coarseGood finePaidMeas finePaid fineGoodMeas fineGood).hasAlgorithm

#print axioms hard_algorithm
#print axioms algorithm
end
end Paper01.DiagAlgorithm



