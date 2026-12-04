import GroupedSurveyCode
import DenseStateKernel

/-! The grouped trial's fixed-alphabet kernel. Its second draw depends on the
physical rows actually observed in the first draw of the same iteration.
Infeasible restricted games are allowed to halt at that point. -/
namespace Paper01.Upper.GroupedKernel
open Finset DenseStage DensePrefix
open scoped Classical BigOperators
noncomputable section

variable {n H N k : ℕ} [NeZero n]

abbrev Outcome (n H N k : ℕ) := GroupedSurveyCode.Tag n H × DensePrefix.Atom n N k

def mass (A : Matrix n) (G : Fin H → Finset (Fin n)) (R : ℕ)
    (B : GroupedSurveyCode.Tag n H → Set (Fin n)) (tape : Tape n N k)
    (v δ : ℝ) (L m t : ℕ) (w : Outcome n H N k) : ℝ :=
  GroupedSurveyCode.prob G R w.1 * DenseStateKernel.weight A (B w.1) tape v δ L m t w.2

theorem mass_nonneg (A : Matrix n) (G : Fin H → Finset (Fin n)) (R : ℕ)
    (B : GroupedSurveyCode.Tag n H → Set (Fin n)) (tape : Tape n N k)
    (v δ : ℝ) (L m t : ℕ) (w : Outcome n H N k) : 0 ≤ mass A G R B tape v δ L m t w :=
  mul_nonneg (GroupedSurveyCode.prob_nonneg G R w.1) (DenseStateKernel.weight_nonneg ..)

theorem mass_total (A : Matrix n) (G : Fin H → Finset (Fin n)) (R : ℕ)
    (B : GroupedSurveyCode.Tag n H → Set (Fin n)) (tape : Tape n N k)
    (v δ : ℝ) (L m t : ℕ) : ∑ w : Outcome n H N k, mass A G R B tape v δ L m t w = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [mass, ← mul_sum, DenseStateKernel.weight_total, mul_one, GroupedSurveyCode.prob_total]

def Good (A : Matrix n) (G : Fin H → Finset (Fin n)) (R : ℕ)
    (B : GroupedSurveyCode.Tag n H → Set (Fin n)) (tape : Tape n N k)
    (v δ η : ℝ) (L m t : ℕ) (w : Outcome n H N k) : Prop :=
  GroupedSurveyCode.Good A G R v δ η w.1 ∧
    ((RestrictedSolve.feasible A (B w.1) v).Nonempty →
      SampleGood A (B w.1) (DensePrefix.write t tape w.2) v δ L m t)

/-- Unconditional probability of a defect in one actual grouped round.
Only the per-row-group, column and two empirical draw counts are inputs.
The strategies sampled from are selected by the local matrix solver. -/
theorem failure (A : Matrix n) (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (G : Fin H → Finset (Fin n)) (R : ℕ) (B : GroupedSurveyCode.Tag n H → Set (Fin n))
    (tape : Tape n N k) (v δ η ξ : ℝ) (L m t : ℕ)
    (hd : 0 < δ) (hη : 0 < η) (hξ : 0 < ξ) (hξ' : ξ < 1)
    (rowCount : R = Paper01.DrawCounts.rowDraws n (Paper01.DrawCounts.netSize n δ) η ξ)
    (colCount : N = Paper01.DrawCounts.columnDraws n (Paper01.DrawCounts.netSize n δ) ((2:ℝ)^m) δ ξ)
    (empBudget : Real.log (2*(n:ℝ)/ξ) ≤ 2*((k+1:ℕ):ℝ)*δ^2) :
    ∑ w ∈ univ.filter (fun w : Outcome n H N k => ¬ Good A G R B tape v δ η L m t w),
      mass A G R B tape v δ L m t w ≤ ((H:ℝ)+3)*ξ := by
  let feasible := fun q => (RestrictedSolve.feasible A (B q) v).Nonempty
  let second := fun (q : GroupedSurveyCode.Tag n H) (a : DensePrefix.Atom n N k) =>
    feasible q → SampleGood A (B q) (DensePrefix.write t tape a) v δ L m t
  have bad (q : GroupedSurveyCode.Tag n H) :
      ∑ a ∈ univ.filter (fun a => ¬ second q a),
        DenseStateKernel.weight A (B q) tape v δ L m t a ≤ 3*ξ := by
    by_cases h : feasible q
    · simpa only [second, h, true_implies] using
        DenseStateKernel.failure_le_draws A hA (B q) tape v δ ξ L m t hd hξ hξ' h colCount empBudget
    · simpa [second, h] using (show (0:ℝ) ≤ 3*ξ by positivity)
  have combined := Paper01.ProductBad.conditional_pair
    (X := GroupedSurveyCode.Tag n H) (Y := DensePrefix.Atom n N k)
    (GroupedSurveyCode.prob G R) (GroupedSurveyCode.prob_nonneg G R) (GroupedSurveyCode.prob_total G R)
    (fun q => DenseStateKernel.weight A (B q) tape v δ L m t)
    (fun q => DenseStateKernel.weight_total A (B q) tape v δ L m t)
    (GroupedSurveyCode.Good A G R v δ η) second (b := 3*ξ) (by positivity)
    (GroupedSurveyCode.failure A hA G v hd hη hξ rowCount) (fun q => by
      apply le_trans _ (bad q)
      apply le_of_eq
      apply sum_congr
      · ext a
        simp only [mem_filter,mem_univ,true_and]
      · intro _ _
        rfl)
  calc
    _ = ∑ w ∈ univ.filter (fun w : GroupedSurveyCode.Tag n H × DensePrefix.Atom n N k =>
         ¬(GroupedSurveyCode.Good A G R v δ η w.1 ∧ second w.1 w.2)),
        GroupedSurveyCode.prob G R w.1 * DenseStateKernel.weight A (B w.1) tape v δ L m t w.2 := by
      apply sum_congr
      · apply filter_congr
        intro w _
        rfl
      · intro _ _
        rfl
    _ ≤ (H:ℝ)*ξ+3*ξ := by
      apply le_trans _ combined
      apply le_of_eq
      apply sum_congr
      · ext w
        simp only [mem_filter,mem_univ,true_and]
      · intro _ _
        rfl
    _ = _ := by ring

#print axioms failure
end
end Paper01.Upper.GroupedKernel
