import SingleLog.PrivateTape
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-! Reindexing a finite uniform private tape by stage and position. -/
namespace Paper01.SingleLog.IndexedTape
open PrivateTape
noncomputable section

universe u

theorem uniform_equiv {U V : Type*} [Fintype U] [Fintype V] (e : U ≃ V) (f : V → ℝ) :
    uniform (fun u => f (e u)) = uniform f := by
  unfold uniform
  rw [e.sum_comp f, Fintype.card_congr e]

/-- Revealing the first ballot leaves a uniform ordered tuple of the rest. -/
theorem uniform_succ {U : Type*} [Fintype U] {k : ℕ} (f : (Fin (k+1) → U) → ℝ) :
    uniform f = uniform (fun u : U => uniform (fun w : Fin k → U => f (Fin.cons u w))) := by
  rw [← uniform_equiv (Fin.consEquiv fun _ : Fin (k+1) => U) f]
  exact uniform_prod _

/-- The chronological coordinates on the recursive private-tape product. -/
def indexed (U : Type u) : (k : ℕ) → Tape U k ≃ (Fin k → U)
  | 0 => {
      toFun := fun _ i => i.elim0
      invFun := fun _ => PUnit.unit
      left_inv := fun w => by cases w; rfl
      right_inv := fun _ => funext fun i => i.elim0 }
  | k+1 => ((Equiv.refl U).prodCongr (indexed U k)).trans
      (Fin.consEquiv fun _ : Fin (k+1) => U)

@[simp] theorem indexed_zero {U : Type u} {k : ℕ} (w : Tape U (k+1)) :
    indexed U (k+1) w 0 = w.1 := by
  change Fin.cons (α := fun _ : Fin (k+1) => U) w.1 (indexed U k w.2) 0 = w.1
  simp

@[simp] theorem indexed_succ {U : Type u} {k : ℕ} (w : Tape U (k+1)) (i : Fin k) :
    indexed U (k+1) w i.succ = indexed U k w.2 i := by
  change Fin.cons (α := fun _ : Fin (k+1) => U) w.1 (indexed U k w.2) i.succ = _
  simp

/-- Stage-major indexing. The index of entry `(a,b)` is `a*K+b`. -/
def blocks (U : Type u) (T K : ℕ) : Tape U (T*K) ≃ (Fin T → Fin K → U) :=
  ((indexed U (T*K)).trans (finProdFinEquiv.symm.arrowCongr (Equiv.refl U))).trans
    (Equiv.curry (Fin T) (Fin K) U)

@[simp] theorem blocks_apply {U : Type u} (T K : ℕ) (w : Tape U (T*K)) (a : Fin T) (b : Fin K) :
    blocks U T K w a b = indexed U (T*K) w (finProdFinEquiv (a,b)) := rfl

/-- Reindexing applies to every event, including those that depend jointly
on all stages and all intermediate states. -/
theorem uniform_blocks {U : Type u} [Fintype U] (T K : ℕ) (f : (Fin T → Fin K → U) → ℝ) :
    uniform (fun w => f (blocks U T K w)) = uniform f :=
  uniform_equiv (blocks U T K) f

open MeasureTheory

/-- The probability of any event on the uniform finite private seed is the
same finite sum as the indicator used in the trajectory estimate. -/
theorem uniform_probability_event {U : Type*} [Fintype U] [Nonempty U]
    [MeasurableSpace U] [MeasurableSingletonClass U] (p : U → Prop) [DecidablePred p] :
    (PMF.uniformOfFintype U).toMeasure.real {w | p w} =
      uniform (fun w => if p w then (1:ℝ) else 0) := by
  have meas : MeasurableSet {w | p w} := Set.toFinite _ |>.measurableSet
  rw [← integral_indicator_one meas, ← uniform_integral]
  congr 1
  funext w
  by_cases h : p w <;> simp [Set.indicator, h]

#print axioms uniform_succ
#print axioms uniform_blocks
#print axioms uniform_probability_event
end
end Paper01.SingleLog.IndexedTape
