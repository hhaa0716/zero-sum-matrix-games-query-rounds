import CrossAverage

/-! Retained actions and the overflow test of the two-batch cross algorithm.
The supplied phase selector may depend on the phase number and *both* current
retained sets. Its local security is used only on the ideal trajectory.
Stopping at overflow gives exactly the same trajectory on a hitting seed. -/
namespace BinaryReduction.CrossHistory

open Finset Paper01.Upper.IntervalSolver BinaryReduction.CrossAverage
open scoped Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]

structure BoardSets (I J : Type*) where
  rows : Finset I
  cols : Finset J

structure Phase (I J : Type*) [Fintype I] [Fintype J] where
  x : Mix I
  y : Mix J
  w : ℝ

variable (A : I → J → ℝ) (δ : ℝ)

def badRows (p : Phase I J) : Finset I :=
  univ.filter (fun i => p.w + δ < mean p.y (A i))

def badCols (p : Phase I J) : Finset J :=
  univ.filter (fun j => mean p.x (fun i => A i j) < p.w - δ)

def extend (S : BoardSets I J) (p : Phase I J) : BoardSets I J :=
  ⟨S.rows ∪ badRows A δ p, S.cols ∪ badCols A δ p⟩

def withinCap (b : ℕ) (p : Phase I J) : Prop :=
  (badRows A δ p).card ≤ b ∧ (badCols A δ p).card ≤ b

variable (seed : BoardSets I J) (selectPhase : ℕ → BoardSets I J → Phase I J)

/-- The uncapped trajectory is a deterministic function of the initial sets. -/
def ideal : ℕ → BoardSets I J
  | 0 => seed
  | t+1 => let S := ideal t; extend A δ S (selectPhase t S)

def phaseAt (t : ℕ) : Phase I J := selectPhase t (ideal A δ seed selectPhase t)

/-- A capped trajectory halts at the first overflow. -/
def capped (b : ℕ) : ℕ → Option (BoardSets I J)
  | 0 => some seed
  | t+1 => (capped b t).bind fun S =>
    let p := selectPhase t S
    if withinCap A δ b p then some (extend A δ S p) else none

local notation "Sₜ" => ideal A δ seed selectPhase
local notation "pₜ" => phaseAt A δ seed selectPhase

theorem rows_mono : Monotone (fun t => (Sₜ t).rows) :=
  monotone_nat_of_le_succ fun _ => subset_union_left

theorem cols_mono : Monotone (fun t => (Sₜ t).cols) :=
  monotone_nat_of_le_succ fun _ => subset_union_left

theorem rows_bad_retain {t u : ℕ} (h : t < u) :
    badRows A δ (pₜ t) ⊆ (Sₜ u).rows :=
  Subset.trans (show badRows A δ (pₜ t) ⊆ (Sₜ (t+1)).rows from subset_union_right)
    (rows_mono A δ seed selectPhase h)

theorem cols_bad_retain {t u : ℕ} (h : t < u) :
    badCols A δ (pₜ t) ⊆ (Sₜ u).cols :=
  Subset.trans (show badCols A δ (pₜ t) ⊆ (Sₜ (t+1)).cols from subset_union_right)
    (cols_mono A δ seed selectPhase h)

/-- Local security is a statement about actual payoffs, checked on retained
opponents. It contains no restriction on actions outside the current sets. -/
def locallySafe (S : BoardSets I J) (p : Phase I J) : Prop :=
  (∀ i ∈ S.rows, mean p.y (A i) ≤ p.w+δ) ∧
  (∀ j ∈ S.cols, p.w-δ ≤ mean p.x (fun i => A i j))

theorem no_second_violation {T : ℕ}
    (safe : ∀ t < T, locallySafe A δ (Sₜ t) (pₜ t)) :
    (∀ i (t u : Fin T), (pₜ t).w+δ < mean (pₜ t).y (A i) →
      (pₜ u).w+δ < mean (pₜ u).y (A i) → t=u) ∧
    (∀ j (t u : Fin T), mean (pₜ t).x (fun i => A i j) < (pₜ t).w-δ →
      mean (pₜ u).x (fun i => A i j) < (pₜ u).w-δ → t=u) := by
  have row {i : I} (t u : Fin T) (htu : t<u)
      (ht : (pₜ t).w+δ < mean (pₜ t).y (A i)) :
      mean (pₜ u).y (A i) ≤ (pₜ u).w+δ := by
    have hmem : i ∈ badRows A δ (pₜ t) := by simpa [badRows] using ht
    exact (safe u u.isLt).1 i (rows_bad_retain A δ seed selectPhase htu hmem)
  have col {j : J} (t u : Fin T) (htu : t<u)
      (ht : mean (pₜ t).x (fun i => A i j) < (pₜ t).w-δ) :
      (pₜ u).w-δ ≤ mean (pₜ u).x (fun i => A i j) := by
    have hmem : j ∈ badCols A δ (pₜ t) := by simpa [badCols] using ht
    exact (safe u u.isLt).2 j (cols_bad_retain A δ seed selectPhase htu hmem)
  constructor
  · intro i t u ht hu
    exact le_antisymm (le_of_not_gt (fun h => (not_lt_of_ge (row u t h hu)) ht))
      (le_of_not_gt (fun h => (not_lt_of_ge (row t u h ht)) hu))
  · intro j t u ht hu
    exact le_antisymm (le_of_not_gt (fun h => (not_lt_of_ge (col u t h hu)) ht))
      (le_of_not_gt (fun h => (not_lt_of_ge (col t u h ht)) hu))

/-- Any threshold family hit everywhere above the cap by the initial sample
is below the cap along a locally safe trajectory. Family membership allows
the selector to choose the actual phase adaptively. -/
theorem cap_of_hitting {T b : ℕ} (family : Phase I J → Prop)
    (member : ∀ t < T, family (pₜ t))
    (rowHit : ∀ p, family p → b < (badRows A δ p).card →
      ∃ i ∈ seed.rows, i ∈ badRows A δ p)
    (colHit : ∀ p, family p → b < (badCols A δ p).card →
      ∃ j ∈ seed.cols, j ∈ badCols A δ p)
    (safe : ∀ t < T, locallySafe A δ (Sₜ t) (pₜ t)) :
    ∀ t < T, withinCap A δ b (pₜ t) := by
  intro t ht
  constructor
  · apply le_of_not_gt
    intro h
    obtain ⟨i,hi,hib⟩ := rowHit _ (member t ht) h
    have hi' : i ∈ (Sₜ t).rows := rows_mono A δ seed selectPhase (Nat.zero_le t) hi
    exact (not_lt_of_ge ((safe t ht).1 i hi')) (by simpa [badRows] using hib)
  · apply le_of_not_gt
    intro h
    obtain ⟨j,hj,hjb⟩ := colHit _ (member t ht) h
    have hj' : j ∈ (Sₜ t).cols := cols_mono A δ seed selectPhase (Nat.zero_le t) hj
    exact (not_lt_of_ge ((safe t ht).2 j hj')) (by simpa [badCols] using hjb)

/-- At every completed prefix, the capped and uncapped executions agree. -/
theorem capped_eq {T b : ℕ} (hcap : ∀ t < T, withinCap A δ b (pₜ t)) :
    ∀ t ≤ T, capped A δ seed selectPhase b t = some (Sₜ t) := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro h
    rw [capped, ih (by omega)]
    simp only [Option.bind_some]
    rw [if_pos (show withinCap A δ b (selectPhase t (Sₜ t)) from hcap t (by omega))]
    rfl

/-- Average output of a completed, locally safe cross run, in paper 01's
value and strategy conventions. -/
theorem cross_history_guarantee {T : ℕ} [NeZero T] [Nonempty I] [Nonempty J]
    (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1) (hδ : 0 ≤ δ)
    (hw : ∀ t < T, (pₜ t).w ∈ Set.Icc (0:ℝ) 1)
    (safe : ∀ t < T, locallySafe A δ (Sₜ t) (pₜ t)) :
    let x := phaseMix (fun t : Fin T => (pₜ t).x)
    let y := phaseMix (fun t : Fin T => (pₜ t).y)
    let w := phaseMean (fun t : Fin T => (pₜ t).w)
    |w-gameValue A| ≤ δ+1/T ∧ fullGap A x y ≤ 2*(δ+1/T) := by
  obtain ⟨ru,cu⟩ := no_second_violation A δ seed selectPhase safe
  obtain ⟨lo,hi,v⟩ := cross_average A hA (fun t : Fin T => (pₜ t).x)
    (fun t : Fin T => (pₜ t).y) (fun t : Fin T => (pₜ t).w) (fun t => hw _ t.isLt)
    δ hδ ru cu
  refine ⟨v, ?_⟩
  unfold fullGap
  calc
    _ ≤ (phaseMean (fun t : Fin T => (pₜ t).w) + (δ+1/T)) -
        (phaseMean (fun t : Fin T => (pₜ t).w) - (δ+1/T)) :=
      sub_le_sub (sup'_le _ _ (fun i _ => hi i)) (le_inf' _ _ (fun j _ => lo j))
    _ = _ := by ring

#print axioms no_second_violation
#print axioms cap_of_hitting
#print axioms capped_eq
#print axioms cross_history_guarantee

end
end BinaryReduction.CrossHistory
