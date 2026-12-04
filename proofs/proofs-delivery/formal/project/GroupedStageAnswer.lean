import GroupedSafeTrial
import DenseStageAnswer

/-! The grouped threshold trial returns the common row/column reply used
by the outer interval algorithm. The schedule is padded to T even if the
known-row LP has already become infeasible. Its terminal row certificate
then uses only rows that have actually been queried. -/

namespace Paper01.Upper.GroupedStageAnswer

open Finset DenseRun DenseStage GroupedTrial GroupedSafeTrial
open scoped Classical
noncomputable section

variable {n N k : ℕ}

def pathReply (A : Matrix n) (tape : Tape n N k) (draws : ℕ → ℕ → Finset (Fin n))
    (v δ : ℝ) (L T : ℕ) : Option (DenseStageAnswer.Reply n) :=
  let B := rows tape draws T T
  if (RestrictedSolve.feasible A B v).Nonempty then some (.inr (column A tape draws T v δ L))
  else (RowSelector.rowPick A B v).map Sum.inl

def answer (A : Matrix n) (tape : Tape n N k) (draws : ℕ → ℕ → Finset (Fin n))
    (v e a : ℝ) : Option (DenseStageAnswer.Reply n) :=
  let H := ⌈1/a⌉₊+1
  let δ := e/(16*((H:ℝ)+1))
  let T := ⌈Real.sqrt (2*(H:ℝ)*(8/a)/e)⌉₊
  pathReply A tape draws v δ (potentialDepth n) T

theorem pathReply_sound [NeZero n] (hn : 1 < n) (A : Matrix n) (tape : Tape n N k)
    (draws : ℕ → ℕ → Finset (Fin n)) (T : ℕ) (hT : 0 < T) (v e a δ : ℝ)
    (he : 0 ≤ e) (ha : 0<a) (hδ : 0<δ) (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (scale : 5*δ + ((⌈1/a⌉₊+1:ℕ):ℝ)*((8/a)+3*T*δ)/(T:ℝ)^2 ≤ e)
    (good : ∀ t < T, (RestrictedSolve.feasible A (rows tape draws T t) v).Nonempty →
      SampleGood A (rows tape draws T t) tape v δ (potentialDepth n) (clippingExponent n a) t)
    (finite : (RestrictedSolve.feasible A (rows tape draws T T) v).Nonempty →
      FiniteCover A tape draws T v δ a (potentialDepth n)) :
    DenseStageAnswer.Sound A v e (pathReply A tape draws v δ (potentialDepth n) T) := by
  dsimp only [pathReply]
  split_ifs with hf
  · have localGood (t : ℕ) (ht : t < T) := good t ht (by
      obtain ⟨z,hz⟩ := hf
      exact ⟨z,hz.1,fun i hi => hz.2 i (GroupedTrial.rows_mono tape draws T ht.le hi)⟩)
    obtain ⟨prob,pay⟩ := actual_output_finite hn A hA tape draws T hT v δ a hδ ha hf localGood
      (finite hf)
    exact ⟨_,rfl,prob,fun i => by linarith [pay i]⟩
  · exact DenseStageAnswer.early_sound A _ v e he hf

theorem answer_sound [NeZero n] (hn : 1 < n) (A : Matrix n) (tape : Tape n N k)
    (draws : ℕ → ℕ → Finset (Fin n)) (v e a : ℝ) (he : 0<e) (ha : 0<a)
    (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1) :
    let H := ⌈1/a⌉₊+1
    let δ := e/(16*((H:ℝ)+1))
    let T := ⌈Real.sqrt (2*(H:ℝ)*(8/a)/e)⌉₊
    (∀ t < T, (RestrictedSolve.feasible A (rows tape draws T t) v).Nonempty →
      SampleGood A (rows tape draws T t) tape v δ (potentialDepth n) (clippingExponent n a) t) →
    ((RestrictedSolve.feasible A (rows tape draws T T) v).Nonempty →
      FiniteCover A tape draws T v δ a (potentialDepth n)) →
    DenseStageAnswer.Sound A v e (answer A tape draws v e a) := by
  intro H δ T good finite
  have hH : 0 < (H:ℝ) := by dsimp [H]; positivity
  have par := InverseMix.multi_mark_parameters hH (by positivity : (0:ℝ)<8/a) he
  exact pathReply_sound hn A tape draws T par.1 v e a δ he.le ha (by dsimp [δ]; positivity)
    hA par.2 good finite

#print axioms answer_sound
end
end Paper01.Upper.GroupedStageAnswer
