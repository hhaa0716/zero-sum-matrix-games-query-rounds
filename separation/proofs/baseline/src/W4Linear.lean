import W4Need

namespace Thin
open Complexity RangeProof Filter Real BinaryReduction.WholeWindow
open MeasureTheory Paper01 Paper01.Adaptive Paper01.FirstReadNormalForm
open Paper01.ValueQueryModel Paper01.Upper.IntervalSolver Finset
open scoped Classical
noncomputable section
variable {n : ℕ} {s Q : ℝ} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem missing_bridge (hs : s<1/2)
    (a : HaltingColumn n μ s Q ∨ Finds n μ s Q) :
    ∃ (S : Fin n → Set Ω) (q : Ω → ℝ),
      (∀ j, MeasurableSet (S j) ∧ (2/3:ℝ) ≤ μ.real (S j)) ∧
      Integrable q μ ∧ (∫ w, q w ∂μ) ≤ Q ∧
      ∀ w, (∑ j, (S j).indicator (fun _ => (1:ℝ)) w) ≤ q w + 1 := by
  rcases a with ⟨ask,out,Y,C,W,ok⟩|⟨R,ask,out,W,ok⟩
  · have u (b : Matched.Board n) := ok (Matched.matrix b) (Matched.binary b)
    refine ⟨fun j => W (Matched.matrix (missing j)),C (Matched.matrix (fullOnes n)),
      fun j => ⟨(u (missing j)).2.1,(u (missing j)).2.2.1⟩,
      (u (fullOnes n)).2.2.2.2.1,(u (fullOnes n)).2.2.2.2.2,?_⟩
    intro w
    choose t stop using (fun b => (u b).1 w)
    let T := univ.sup t
    have good (b : Matched.Board n) := stop b T (le_sup (mem_univ b))
    rw [← (good (fullOnes n)).2]
    refine missing_count (ask w) (out w) T hs
      (fun j => w∈W (Matched.matrix (missing j))) ?_
    intro j hj
    have y := (good (missing j)).1
    exact y.symm ▸ (u (missing j)).2.2.2.1 w hj
  have u (b : Matched.Board n) := ok (Matched.matrix b) (Matched.binary b)
  refine ⟨fun j => W (Matched.matrix (missing j)),
    fun w => (Matched.Reads (ask w) R (fullOnes n):ℝ),
    fun j => ⟨(u (missing j)).1,(u (missing j)).2.1⟩,
    (u (fullOnes n)).2.2.2.1,(u (fullOnes n)).2.2.2.2,?_⟩
  intro w
  exact missing_count (ask w) (out w) R hs (fun j => w∈W (Matched.matrix (missing j)))
    (fun j => (u (missing j)).2.2.1 w)

theorem column_linear (hs : s<1/2) (a : HaltingColumn n μ s Q ∨ Finds n μ s Q) :
    (n:ℝ)*(2/3) - 1 ≤ Q := by
  obtain ⟨S,q,v,hi,hq,cost⟩ := missing_bridge hs a
  let f (j : Fin n) := (S j).indicator (fun _ => (1:ℝ))
  have i (j) (_ : j ∈ univ) : Integrable (f j) μ := (integrable_const _).indicator (v j).1
  have l : (∫ w, ∑ j, f j w ∂μ) ≤ ∫ w, q w + 1 ∂μ :=
    integral_mono (integrable_finsetSum _ i) (hi.add (integrable_const _)) cost
  have e (j) : 2/3 ≤ ∫ w, f j w ∂μ :=
    (v j).2.trans_eq (integral_indicator_one (v j).1).symm
  rw [integral_finsetSum _ i,integral_add hi (integrable_const _)] at l
  simp only [integral_const,probReal_univ,one_smul] at l
  have r := sum_le_sum (s:=univ) (fun j _ => e j)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at r
  linarith

#print axioms missing_bridge
#print axioms column_linear
end
end Thin
