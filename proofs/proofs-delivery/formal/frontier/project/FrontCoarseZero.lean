import FrontUpperBridge

/-! At unit full-gap tolerance a fixed pair of pure strategies and the
midpoint estimate are always correct, without any query or batch. -/
namespace Paper01.FrontCoarseZero

open BinaryReduction WholeWindow MeasureTheory Adaptive PathCollision ValueQueryModel
open Upper Upper.IntervalSolver
noncomputable section

def law (_ : ℕ) : Measure Unit := Measure.dirac ()

instance (n : ℕ) : IsProbabilityMeasure (law n) := by unfold law; infer_instance

theorem family (D : InputClass) (t : Task) : Family law D t 1 0 (fun _ => 0) := by
  intro n hn
  let : NeZero n := ⟨hn.ne'⟩
  let x : Mix (Fin n) := ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩
  let b := initial x x
  let ask : Unit → Rule (Cell n) ℚ := fun _ _ _ => []
  refine ⟨ask,fun _ _ => FrontUpperBridge.readTask t b,?_⟩
  intro A hA
  have bounds (i j : Fin n) : (A i j : ℝ) ∈ Set.Icc (0:ℝ) 1 := by
    obtain ⟨lo,hi⟩ := allowed_bounded hA i j
    exact ⟨by exact_mod_cast lo,by exact_mod_cast hi⟩
  have correct := output_guarantee (sound_initial bounds x x) (s:=1) (by norm_num [initial,width])
  have good : Good A 1 t (FrontUpperBridge.readTask t b) := by
    cases t with
    | value => exact correct.2
    | gap => exact correct.1
    | both => exact ⟨correct.2,correct.1⟩
  let win : Set Unit := fun _ => Good A 1 t (FrontUpperBridge.readTask t b)
  have success : (2/3:ℝ) ≤ (law n).real win := by
    have allWin : win = Set.univ := Set.eq_univ_iff_forall.mpr fun _ => good
    rw [allWin]; norm_num [Measure.real]
  have perf := CrossOriginalModel.performance_of_pathwise (law n) ask 0 A 0 win (fun _ => le_rfl) success
  rw [Nat.cast_zero] at perf
  convert perf using 1
  ext w
  change Good A 1 t (FrontUpperBridge.readTask t b) ↔ _
  exact ⟨fun _ => good, fun _ => good⟩

/-- The budget is identically zero. The same unit-precision algorithm works
on the binary promise and on the full class of bounded rational boards. -/
theorem attains (D : InputClass) (t : Task) (a : ℝ) :
    FrontBudget.ExponentBudget a (fun _ => 0) ∧ Family law D t 1 0 (fun _ => 0) := by
  refine ⟨?_,family D t⟩
  intro δ _
  exact Filter.Eventually.of_forall fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem feasible (t : Task) (a : ℝ) : FrontRates.Feasible.{0} t a 1 0 :=
  ⟨fun _ => Unit, fun _ => inferInstance, law, fun _ => inferInstance,
    fun _ => 0, attains .rational t a⟩

end
end Paper01.FrontCoarseZero
