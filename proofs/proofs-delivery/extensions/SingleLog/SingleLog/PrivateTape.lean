import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Tactic

/-! A finite private tape fixed before the unknown input is equivalent to a
fresh uniform ticket order at every step, even when all later decisions use
the complete earlier history. The evolving state need not be a finite type. -/
namespace Paper01.SingleLog.PrivateTape

universe u v
open Finset
open MeasureTheory
open scoped BigOperators
noncomputable section

def uniform {U : Type*} [Fintype U] (f : U → ℝ) : ℝ :=
  (∑ u, f u) / Fintype.card U

theorem uniform_const {U : Type*} [Fintype U] [Nonempty U] (a : ℝ) :
    uniform (fun _ : U => a) = a := by
  simp [uniform, Fintype.card_ne_zero]

theorem uniform_prod {U V : Type*} [Fintype U] [Fintype V] (f : U × V → ℝ) :
    uniform f = uniform (fun u => uniform (fun v => f (u,v))) := by
  unfold uniform
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp only [div_eq_mul_inv, mul_inv_rev, ← sum_mul]
  ring

theorem uniform_integral {U : Type*} [Fintype U] [Nonempty U] [MeasurableSpace U]
    [MeasurableSingletonClass U] (f : U → ℝ) :
    (∫ z, f z ∂(PMF.uniformOfFintype U).toMeasure) = uniform f := by
  classical
  rw [integral_fintype Integrable.of_finite]
  have weight (z : U) : (PMF.uniformOfFintype U).toMeasure.real {z} = 1/(Fintype.card U:ℝ) := by
    rw [measureReal_def, PMF.toMeasure_uniformOfFintype_apply _ (measurableSet_singleton z),
      ENNReal.toReal_div]
    simp
  unfold uniform
  simp only [weight, smul_eq_mul, ← mul_sum]
  ring

/-- A finite sequence of independent private ballots, represented in
chronological order. Either component of a ballot can itself be a pair
of permutations, one for each player. -/
def Tape (U : Type u) : ℕ → Type u
  | 0 => PUnit
  | k+1 => U × Tape U k

instance tapeFintype (U : Type u) [Fintype U] (k : ℕ) : Fintype (Tape U k) := by
  induction k with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ k ih =>
    letI := ih
    exact inferInstanceAs (Fintype (U × Tape U k))

instance tapeNonempty (U : Type u) [Nonempty U] (k : ℕ) : Nonempty (Tape U k) := by
  induction k with
  | zero => exact ⟨PUnit.unit⟩
  | succ k ih =>
    exact inferInstanceAs (Nonempty (U × Tape U k))

def replay {S : Type v} {U : Type u} (step : ℕ → S → U → S) :
    (k : ℕ) → ℕ → S → Tape U k → S
  | 0, _, s, _ => s
  | k+1,t,s,w => replay step k (t+1) (step t s w.1) w.2

def iterate {S : Type v} {U : Type u} [Fintype U]
    (step : ℕ → S → U → S) (test : S → ℝ) : ℕ → ℕ → S → ℝ
  | 0, _, s => test s
  | k+1,t,s => uniform fun u => iterate step test k (t+1) (step t s u)

theorem replay_eq_iterate {S : Type v} {U : Type u} [Fintype U]
    (step : ℕ → S → U → S) (test : S → ℝ) (k t : ℕ) (s : S) :
    uniform (fun w : Tape U k => test (replay step k t s w)) =
      iterate step test k t s := by
  induction k generalizing t s with
  | zero =>
    let _ : Nonempty (Tape U 0) := ⟨PUnit.unit⟩
    exact uniform_const (test s)
  | succ k ih =>
    change uniform (fun w : U × Tape U k => test (replay step k (t+1) (step t s w.1) w.2))
      = uniform (fun u : U => iterate step test k (t+1) (step t s u))
    rw [uniform_prod]
    congr 1
    funext u
    exact ih (t+1) (step t s u)

theorem tape_law_iterates {S : Type v} {U : Type u} [Fintype U] [Nonempty U]
    (step : ℕ → S → U → S) (test : S → ℝ) (k t : ℕ) (s : S)
    [MeasurableSpace (Tape U k)] [MeasurableSingletonClass (Tape U k)] :
    (∫ z, test (replay step k t s z) ∂(PMF.uniformOfFintype (Tape U k)).toMeasure) =
      iterate step test k t s := by rw [uniform_integral, replay_eq_iterate]

#print axioms replay_eq_iterate
#print axioms tape_law_iterates
end
end Paper01.SingleLog.PrivateTape
