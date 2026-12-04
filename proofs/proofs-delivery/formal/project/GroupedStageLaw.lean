import GroupedTransition
import GroupedStageAnswer
import TrialPaths

/-! Actual finite probability law for a whole grouped threshold trial.
Each state first samples H groups selected from its marking history, then
solves the restricted LP after reading these rows, and finally draws the
column, dual-row and estimation-column samples. -/
namespace Paper01.Upper.GroupedStageLaw

open Finset DenseStage Paper01.DrawCounts
open scoped Classical
noncomputable section

variable {n N k : ℕ} [NeZero n]

abbrev Choices (n T H N k : ℕ) := Fin T → GroupedKernel.Outcome n H N k

def pathMass (A : Matrix n) (v δ _η : ℝ) (L m T H R : ℕ)
    (base : GroupedPrefix.State n N k) (w : Choices n T H N k) : ℝ :=
  TrialPaths.pathWeight (fun t st => GroupedTransition.kernel A T H R v δ L m st t)
    (fun t st => GroupedTransition.advance A T H R v δ L st t) 0 base w

def leaf (A : Matrix n) (v δ : ℝ) (L T H R : ℕ)
    (base : GroupedPrefix.State n N k) (w : Choices n T H N k) : GroupedPrefix.State n N k :=
  TrialPaths.leaf (fun t st => GroupedTransition.advance A T H R v δ L st t) 0 base w

theorem nonneg (A : Matrix n) (v δ η : ℝ) (L m T H R : ℕ)
    (base : GroupedPrefix.State n N k) (w : Choices n T H N k) :
    0 ≤ pathMass A v δ η L m T H R base w := by
  exact TrialPaths.nonneg _ _ (fun t st a => GroupedTransition.nonneg A T H R v δ L m st t a) _ _ _

theorem total (A : Matrix n) (v δ η : ℝ) (L m T H R : ℕ)
    (base : GroupedPrefix.State n N k) :
    ∑ w : Choices n T H N k, pathMass A v δ η L m T H R base w = 1 := by
  exact TrialPaths.total _ _ (fun t st => GroupedTransition.total A T H R v δ L m st t) _ _ _

theorem event_mass (A : Matrix n) (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (v δ η ξ : ℝ) (L m T H R : ℕ) (hd : 0<δ) (hη : 0<η) (hξ : 0<ξ) (hξ' : ξ<1)
    (rowCount : R = rowDraws n (netSize n δ) η ξ)
    (colCount : N = columnDraws n (netSize n δ) ((2:ℝ)^m) δ ξ)
    (empBudget : Real.log (2*(n:ℝ)/ξ) ≤ 2*((k+1:ℕ):ℝ)*δ^2)
    (base : GroupedPrefix.State n N k) (event : GroupedPrefix.State n N k → Prop)
    (endGood : ∀ st, GroupedPrefix.validPrefix A st T H v δ η L m T → ¬event st) :
    ∑ w ∈ univ.filter (fun w : Choices n T H N k => event (leaf A v δ L T H R base w)),
      pathMass A v δ η L m T H R base w ≤ T * (((H:ℝ)+3)*ξ) := by
  unfold leaf pathMass
  rw [TrialPaths.event_eq]
  apply TrialTree.first_failure _ _
    (fun t st a => GroupedTransition.nonneg A T H R v δ L m st t a)
    (fun t st => GroupedTransition.total A T H R v δ L m st t)
    (fun j st => GroupedPrefix.validPrefix A st T H v δ η L m j) _ _ _
    (by positivity) _ endGood base (GroupedPrefix.validPrefix_zero A base T H v δ η L m)
  intro j hj st prev
  exact GroupedTransition.bad_next A hA T H R v δ η ξ L m st j hj prev hd hη hξ hξ' rowCount colCount empBudget

def pathReply (A : Matrix n) (v e _a : ℝ) (T H R : ℕ)
    (base : GroupedPrefix.State n N k) (w : Choices n T H N k) : Option (DenseStageAnswer.Reply n) :=
  let δ := e/(16*((H:ℝ)+1))
  let st := leaf A v δ (potentialDepth n) T H R base w
  GroupedStageAnswer.pathReply A st.tape st.draws v δ (potentialDepth n) T

theorem path_bad_mass (hn : 1<n) (A : Matrix n) (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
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
        ¬ DenseStageAnswer.Sound A v e (pathReply A v e a T H R base w)),
      pathMass A v δ η L m T H R base w ≤ T * (((H:ℝ)+3)*ξ) := by
  intro δ η L m rowCount colCount empBudget
  have hHr : 0 < (H:ℝ) := by rw [hH]; positivity
  have htpos : 0<T := by rw [hT]; exact (InverseMix.multi_mark_parameters hHr (by positivity : 0<8/a) he).1
  have hd : 0<δ := by dsimp [δ]; positivity
  have hη : 0<η := by
    change 0 < (n:ℝ)^(-a)/(T:ℝ)
    exact div_pos (Real.rpow_pos_of_pos (by positivity) _) (Nat.cast_pos.mpr htpos)
  let ev (st : GroupedPrefix.State n N k) :=
    ¬ DenseStageAnswer.Sound A v e (GroupedStageAnswer.pathReply A st.tape st.draws v δ L T)
  have terminal (st : GroupedPrefix.State n N k)
      (pref : GroupedPrefix.validPrefix A st T H v δ η L m T) : ¬ ev st := by
    subst H
    subst T
    apply not_not.mpr
    apply GroupedStageAnswer.answer_sound hn A st.tape st.draws v e a he ha hA
    · intro t ht
      exact (pref t ht).2
    · intro _ t ht _ h
      exact (pref t ht).1 h
  apply le_trans _ (event_mass A hA v δ η ξ L m T H R hd hη hξ hξ' rowCount colCount empBudget base ev terminal)
  apply le_of_eq
  apply sum_congr
  · exact @Finset.filter_congr_decidable _ univ
      (fun w : Choices n T H N k => ¬DenseStageAnswer.Sound A v e (pathReply A v e a T H R base w))
      (fun w => inferInstanceAs (Decidable (¬DenseStageAnswer.Sound A v e (pathReply A v e a T H R base w))))
      (fun w => Classical.propDecidable (ev (leaf A v δ L T H R base w)))
  · intro _ _
    rfl

#print axioms path_bad_mass
end
end Paper01.Upper.GroupedStageLaw
