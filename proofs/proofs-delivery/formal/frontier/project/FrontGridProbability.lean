import FrontGrid
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! Shared private randomness suffices for all thresholds. Only the
failure probability and measurability of each separate trial are needed. -/
namespace Paper01.FrontGridProbability

open Finset MeasureTheory Upper.IntervalSolver
open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem simultaneous {K : Type*} [Fintype K] (E : K → Set Ω) (p : K → ℝ)
    (meas : ∀ k, MeasurableSet (E k)) (prob : ∀ k, 1-p k ≤ μ.real (E k)) :
    1 - ∑ k, p k ≤ μ.real {w | ∀ k, w ∈ E k} := by
  classical
  let F (k : K) := (E k)ᶜ
  have upper (k : K) : μ.real (F k) ≤ p k := by
    rw [show F k = (E k)ᶜ from rfl,measureReal_compl (meas k),probReal_univ]
    linarith [prob k]
  have bound := (measureReal_iUnion_fintype_le (μ := μ) F).trans
    (sum_le_sum (fun k _ => upper k))
  have equal : {w | ∀ k, w ∈ E k} = (⋃ k, F k)ᶜ := by
    ext w
    simp [F]
  rw [equal,measureReal_compl (MeasurableSet.iUnion fun k => (meas k).compl),probReal_univ]
  linarith

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

/-- An observation-based decoder with the same output as the grid rule
inherits both precision guarantees on a single event. -/
theorem joint {A : I → J → ℝ} (bounded : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    {M : ℕ} (hM : 0 < M) {s e ε : ℝ} (he : 0 ≤ e)
    (precision : 1 / (M : ℝ) + 2*e ≤ s)
    (r : Ω → Fin (M+1) → Reply I J) (x : Mix I) (y : Mix J)
    (out : Ω → State I J) (eqn : ∀ z, out z = FrontGrid.finish M e (r z) x y)
    (meas : ∀ i : Fin (M+1), MeasurableSet {z | FrontGrid.Good A (i.val / (M:ℝ)) e (r z i)})
    (each : ∀ i : Fin (M+1), 1-ε ≤ μ.real {z | FrontGrid.Good A (i.val / (M:ℝ)) e (r z i)})
    (allocation : (M+1 : ℝ)*ε ≤ 1/3) :
    (2/3 : ℝ) ≤ μ.real {z | fullGap A (out z).row (out z).col ≤ s ∧
      |midpoint (out z)-gameValue A| ≤ s/2} := by
  let E (i : Fin (M+1)) : Set Ω := {z | FrontGrid.Good A (i.val / (M:ℝ)) e (r z i)}
  have allwin := simultaneous μ E (fun _ => ε) meas each
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at allwin
  have pass : {z | ∀ i, z ∈ E i} ⊆ {z | fullGap A (out z).row (out z).col ≤ s ∧
      |midpoint (out z)-gameValue A| ≤ s/2} := by
    intro z hz
    rw [Set.mem_ofPred_eq,eqn]
    exact FrontGrid.finish_correct bounded hM he precision (r z) hz x y
  exact (show (2/3:ℝ) ≤ μ.real {z | ∀ i, z ∈ E i} by linarith).trans (measureReal_mono pass)

end Paper01.FrontGridProbability
