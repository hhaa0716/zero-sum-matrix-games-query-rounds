import C5Full
import Batch2Final

namespace Complexity
open Paper01 Paper01.Adaptive Paper01.PathCollision Paper01.FirstReadNormalForm
open Paper01.ValueQueryModel Paper01.Upper.IntervalSolver Paper01.Upper.OutputMatch
open BinaryReduction.WholeWindow MeasureTheory Bandit Filter Real RangeProof
noncomputable section
universe u
variable {n : ℕ} [NeZero n] {D : InputClass} {s Q : ℝ} {t : BinaryReduction.WholeWindow.Task}

open Batch2
open scoped Classical
variable {T B K J : ℕ} [NeZero T] {U : ℝ}

def Implemented (n T B K J : ℕ) [NeZero n] [NeZero T] :=
   ∃ S M : Type, ∀ p, Prob p → Nonempty (Simulator S M (@board n J) p T B K)

/-- The full pathwise requirements, retaining the stronger 3/4 success
probability for the original statement in the appendix. -/
def Exact (n : ℕ) [NeZero n] (D : InputClass) (s : ℝ) (R : ℕ) (q : ℝ) :=
  ∃ (Ω : Type) (_ : Fintype Ω) (m : MeasurableSpace Ω), letI := m
    ∃ (μ : Measure Ω), IsProbabilityMeasure μ ∧ MeasurableSingletonClass Ω ∧
    ∃ (ask : Ω → Rule (Cell n) ℚ) (out : Ω → Transcript (Cell n) ℚ → Output .both n),
      ∀ A : MatrixInput n, Allowed D A →
      (∀ w, let tr := observe ask R A w
            (addresses tr).card = queryCount tr ∧ (queryCount tr:ℝ) ≤ q) ∧
      3/4 ≤ μ.real {w | Good A s .both (out w (observe ask R A w))}

theorem Exact.forget {R : ℕ} (x : Exact n D s R Q) (ht : t = .gap ∨ t = .both) :
    Limited n D t s R Q := by
  obtain ⟨Ω,fi,m,μ,prob,sg,ask,out,h⟩ := x
  let := m
  let := fi
  let := sg
  rcases ht with rfl|rfl
  · refine ⟨Ω,fi,m,μ,prob,sg,ask,fun w tr => (out w tr).2,?_⟩
    intro A hA
    refine ⟨(h A hA).1,le_trans (by norm_num : (2:ℝ)/3 ≤ 3/4) ?_⟩
    apply (h A hA).2.trans
    exact measureReal_mono (fun w hw => hw.2)
  · exact ⟨Ω,fi,m,μ,prob,sg,ask,out,fun A hA =>
      ⟨(h A hA).1,le_trans (by norm_num) (h A hA).2⟩⟩

theorem chance3 {I : Type} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {q : I → ℝ} (h : Prob q) (S : Set I) (f : I → ℝ) (e : E q f < 1/4)
    (hf : ∀ i, i ∉ S → f i = 1) (nn : ∀ i, 0 ≤ f i) :
    3/4 ≤ (coins h).toMeasure.real S := by
  have a : (∫ i, S.indicator (fun _ => (1:ℝ)) i ∂(coins h).toMeasure) =
      (coins h).toMeasure.real S := integral_indicator_one (Set.toFinite S).measurableSet
  have b : (coins h).toMeasure.real S = E q (S.indicator (fun _ => 1)) := by
    rw [← a];simp [PMF.integral_eq_sum,coins,E,ENNReal.toReal_ofReal,h.1]
  rw [b]
  have c : E q (fun i => 1-f i) ≤ E q (S.indicator (fun _ => 1)) := by
    apply E_mono h
    intro i
    by_cases hi : i∈S
    · simp [hi,nn]
    · simp [hi,hf i hi]
  rw [E_sub,E_const h] at c
  linarith

set_option maxHeartbeats 650000 in
theorem transfer (D : InputClass) (h : Parameters n T B K U) (hJ : 0 < J)
    (target : 32768*(U/T) + 2*(1/J:ℝ) ≤ s)
    (sim : Implemented n T B K J) :
    Exact n D s (2*Batch2.cap T B) (↑(min (n^2) (6*n*B*Batch2.cap T B))) := by
  obtain ⟨S,M,runSim⟩ := sim
  obtain ⟨Ω,fi,k,m,C,tot,bill,good⟩ := Batch2.query_bound h hJ target runSim
  let := fi
  let meas : MeasurableSpace Ω := ⊤
  let sg : MeasurableSingletonClass Ω := ⟨fun _ => trivial⟩
  let q : Ω → ℝ := fun t => (m t:ℝ)/(2:ℝ)^k
  have hq : Prob q := by
    refine ⟨fun t => by unfold q;positivity,?_⟩
    have e : (∑ t, (m t:ℝ)) = (2:ℝ)^k := by exact_mod_cast tot
    simp only [q,div_eq_mul_inv,← Finset.sum_mul,e,mul_inv_cancel₀ (by positivity : (2:ℝ)^k ≠ 0)]
  let b := Batch2.cap T B
  let dec := fun w tr => pack .both ((C w).read b tr)
  refine ⟨Ω,fi,meas,(coins hq).toMeasure,inferInstance,sg,fun w => (C w).rule,dec,?_⟩
  intro A hA
  let L : Raw n := fun i => A i.1 i.2
  have u := good L (fun i => allowed_bounded hA _ _)
  refine ⟨fun w => ⟨(bill w L).2.1,Nat.cast_le.mpr (bill w L).2.2⟩,?_⟩
  apply chance3 hq _ _ u
  · intro i hi
    unfold Batch2.failure
    split
    · rename_i succ
      exact False.elim (hi (packGood .both A _ succ))
    · rfl
  · intro i;unfold Batch2.failure;split <;> norm_num

#print axioms Exact.forget
#print axioms chance3
#print axioms transfer
end
end Complexity

