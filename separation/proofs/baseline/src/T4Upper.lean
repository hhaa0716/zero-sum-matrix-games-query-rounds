import T4Budget
import T4Causal
import T4Measure

namespace Bandit
open Batch2 Real Finset
noncomputable section
variable {n : ℕ} [NeZero n]

open Paper01 Paper01.Adaptive Paper01.PathCollision Paper01.FirstReadNormalForm
open Paper01.ValueQueryModel MeasureTheory BinaryReduction.WholeWindow
open Paper01.Upper.IntervalSolver
def Limited (n : ℕ) [NeZero n] (D : InputClass) (t : BinaryReduction.WholeWindow.Task)
    (s : ℝ) (R : ℕ) (q : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (m : MeasurableSpace Ω),
    letI := m
    ∃ (μ : Measure Ω), IsProbabilityMeasure μ ∧ MeasurableSingletonClass Ω ∧
    ∃ (ask : Ω → Rule (Cell n) ℚ) (out : Ω → Transcript (Cell n) ℚ → Output t n),
      ∀ A : MatrixInput n, Allowed D A →
      (∀ w, let tr := observe ask R A w
            (addresses tr).card = queryCount tr ∧ (queryCount tr:ℝ) ≤ q) ∧
      2/3 ≤ μ.real {w | Good A s t (out w (observe ask R A w))}

theorem Limited.model {D : InputClass} {t : BinaryReduction.WholeWindow.Task} {s Q : ℝ} {R : ℕ}
    (h : Limited n D t s R Q) :
    ∃ (Ω : Type) (m : MeasurableSpace Ω), letI := m
      ∃ (μ : Measure Ω), IsProbabilityMeasure μ ∧ FirstReadAlgorithm (n:=n) μ D t s R Q := by
  obtain ⟨Ω,fi,m,μ,prob,sg,ask,out,ok⟩ := h
  let := m
  let := fi
  let := prob
  let := sg
  refine ⟨Ω,m,μ,prob,ask,out,?_⟩
  intro A ha
  let c := fun w => ((addresses (observe ask R A w)).card:ℝ)
  have bnd (w : Ω) : c w ≤ Q := by unfold c;rw [((ok A ha).1 w).1];exact ((ok A ha).1 w).2
  have hi : Integrable c μ := Integrable.of_bound (measurable_of_finite _).aestronglyMeasurable Q
    (Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ c w by unfold c;positivity)]
      exact bnd w)
  refine ⟨measurable_of_finite _,hi,?_,(Set.toFinite _).measurableSet,(ok A ha).2⟩
  exact (integral_mono hi (integrable_const Q) bnd).trans_eq (by simp)

set_option maxHeartbeats 800000 in
theorem value_upper (D : InputClass) (n : ℕ) [NeZero n] {s : ℝ} (hs : 0<s) (hs1 : s<1) :
    Limited n D .value s (steps n s) (3000003*min ((n:ℝ)^2) (n/s^2)) := by
  let T := steps n s
  let N := seed n T
  let η := (√(T:ℝ))⁻¹
  let Ω := Tape N T
  let : MeasurableSpace Ω := ⊤
  let : MeasurableSingletonClass Ω := ⟨fun _ => trivial⟩
  let p := coins (pu Ω)
  choose ask out hit using (fun w : Ω => realizes η T w (blank n))
  refine ⟨Ω,inferInstance,inferInstance,p.toMeasure,inferInstance,inferInstance,ask,
    fun w h => out w h / (T:ℝ),?_⟩
  intro A hA
  let B : Raw n := fun c => A c.1 c.2
  have ok (i j : Fin n) : read B i j ∈ Set.Icc (0:ℝ) 1 := by
    have u := allowed_bounded hA i j
    change ((A i j:ℚ):ℝ) ∈ Set.Icc (0:ℝ) 1
    exact ⟨by exact_mod_cast u.1,by exact_mod_cast u.2⟩
  let g := Game.make _ ok
  constructor
  · intro w
    exact ⟨(hit w B).2.1,(Nat.cast_le.mpr (hit w B).2.2).trans (cap n hs hs1)⟩
  apply chance (pu Ω) _ (fun w => miss g T s (play g.A η T w (blank n))) (accuracy g hs)
  intro w
  have e : out w (observe ask T A w) = play g.A η T w (blank n) := (hit w B).1
  classical
  rw [Set.indicator_apply]
  simp only [Set.mem_ofPred_eq]
  change (if |out w (observe ask T A w)/T-gameValue g.A| ≤ s/2 then (1:ℝ) else 0) = _
  rw [e,← g.exact]
  unfold miss;split <;> norm_num

#print axioms Limited.model
#print axioms value_upper
end
end Bandit

