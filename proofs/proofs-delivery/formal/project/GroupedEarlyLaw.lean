import GroupedEarlyExit
import GroupedStageLaw

/-! Evaluate the manuscript's early-stop reply on the same concrete
finite paths and conditional path weights as the padded grouped trial. -/

namespace Paper01.Upper.GroupedEarlyExit

open Finset DenseStage GroupedStageLaw Paper01.DrawCounts
open scoped Classical
noncomputable section

variable {n N k : ℕ} [NeZero n]

theorem stopped_bad_mass (hn : 1<n) (A : Matrix n) (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (v e a ξ : ℝ) (he : 0<e) (ha : 0<a) (hξ : 0<ξ) (hξ' : ξ<1)
    (T H R : ℕ) (hH : H=⌈1/a⌉₊+1) (hT : T=⌈Real.sqrt (2*(H:ℝ)*(8/a)/e)⌉₊)
    (base : GroupedPrefix.State n N k) :
    let δ := e/(16*((H:ℝ)+1))
    let η := (n:ℝ)^(-a)/(T:ℝ)
    let L := potentialDepth n
    let m := clippingExponent n a
    R = rowDraws n (netSize n δ) η ξ →
    N = columnDraws n (netSize n δ) ((2:ℝ)^m) δ ξ →
    Real.log (2*(n:ℝ)/ξ) ≤ 2*((k+1:ℕ):ℝ)*δ^2 →
    ∑ w ∈ univ.filter (fun w : Choices n T H N k =>
      ¬ DenseStageAnswer.Sound A v e (loop A (leaf A v δ L T H R base w) T H v δ L T 0)),
        pathMass A v δ η L m T H R base w ≤ T * (((H:ℝ)+3)*ξ) := by
  intro δ η L m rowCount colCount empBudget
  have hHr : 0 < (H:ℝ) := by rw [hH]; positivity
  have par := InverseMix.multi_mark_parameters hHr (by positivity : 0<8/a) he
  have htpos : 0<T := by rw [hT]; exact par.1
  have hd : 0<δ := by dsimp [δ]; positivity
  have hη : 0<η := by
    change 0 < (n:ℝ)^(-a)/(T:ℝ)
    exact div_pos (Real.rpow_pos_of_pos (by positivity) _) (Nat.cast_pos.mpr htpos)
  let ev (st : GroupedPrefix.State n N k) := ¬ DenseStageAnswer.Sound A v e (loop A st T H v δ L T 0)
  have terminal (st : GroupedPrefix.State n N k)
      (pref : GroupedPrefix.validPrefix A st T H v δ η L m T) : ¬ ev st := by
    have scale : 5*δ+(H:ℝ)*((8/a)+3*T*δ)/(T:ℝ)^2 ≤ e := by rw [hT]; exact par.2
    subst H
    exact not_not_intro (loop_sound hn A st T htpos v e a δ he.le ha hd hA scale pref)
  apply le_trans _ (event_mass A hA v δ η ξ L m T H R hd hη hξ hξ' rowCount colCount empBudget base ev terminal)
  apply le_of_eq
  apply sum_congr
  · exact @Finset.filter_congr_decidable _ univ
      (fun w : Choices n T H N k => ¬DenseStageAnswer.Sound A v e (loop A (leaf A v δ L T H R base w) T H v δ L T 0))
      (fun w => inferInstanceAs (Decidable (¬DenseStageAnswer.Sound A v e
        (loop A (leaf A v δ L T H R base w) T H v δ L T 0))))
      (fun w => Classical.propDecidable (ev (leaf A v δ L T H R base w)))
  · intro _ _
    rfl

#print axioms stopped_bad_mass
end
end Paper01.Upper.GroupedEarlyExit
