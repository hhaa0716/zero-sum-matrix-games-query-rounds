import SingleLog.BallotUpdate
import SingleLog.FloorExpectation

/-! Direct conditional drift of the two-sided process with the actual
first-ticket floor sampler. The current active sets and weights may be
chosen by the entire past transcript. -/
namespace Paper01.SingleLog.FloorPairUpdate

open Finset PrivateTape PermutationSampler BallotUpdate FloorExpectation
open scoped BigOperators
noncomputable section

theorem floor_pair_drift {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {M H br bc : ℕ}
    (rows : Finset I) (cols : Finset J) (wr : I → ℝ) (wc : J → ℝ)
    (pr pc η : ℝ) (A : I → J → ℝ) (pay : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1)
    (passive : 0 ≤ pr+pc) (rate : 0 ≤ η) (hH : 0 < H)
    (rowLower : ∀ i ∈ rows, 1/(2:ℝ)^M ≤ wr i)
    (colLower : ∀ j ∈ cols, 1/(2:ℝ)^M ≤ wc j)
    (rowBound : ∀ i ∈ rows, ⌊(H:ℝ)*wr i⌋₊ ≤ br)
    (colBound : ∀ j ∈ cols, ⌊(H:ℝ)*wc j⌋₊ ≤ bc)
    (rowPositive : ∃ i ∈ rows, 0 < ⌊(H:ℝ)*wr i⌋₊)
    (colPositive : ∃ j ∈ cols, 0 < ⌊(H:ℝ)*wc j⌋₊) :
    let r := (floorProfile rows H wr rowBound rowPositive).pick
    let c := (floorProfile cols H wc colBound colPositive).pick
    uniform (fun p : Ballot I br × Ballot J bc =>
      afterSide rows wr pr η (fun i => A i (c p.2)) (r p.1) +
      afterSide cols wc pc η (fun j => 1 - A (r p.1) j) (c p.2)) ≤
      (1+η*((2:ℝ)^M/H)) * (pr + (∑ i ∈ rows, wr i) + pc + (∑ j ∈ cols, wc j)) := by
  have lpos : (0:ℝ) < 1/(2:ℝ)^M := by positivity
  have mr : 0 < ∑ i ∈ rows, wr i :=
    sum_pos (fun i hi => lpos.trans_le (rowLower i hi)) (by obtain ⟨i,hi,_⟩ := rowPositive; exact ⟨i,hi⟩)
  have mc : 0 < ∑ j ∈ cols, wc j :=
    sum_pos (fun j hj => lpos.trans_le (colLower j hj)) (by obtain ⟨j,hj,_⟩ := colPositive; exact ⟨j,hj⟩)
  apply pair_drift rows cols wr wc pr pc η ((2:ℝ)^M/H) _ _ A pay mr mc passive rate (by positivity)
  · intro f hf
    have e := (abs_le.mp (floor_pick_payoff rows wr f hH rowLower (fun i _ => hf i)
      rowBound rowPositive)).1
    linarith only [e]
  · intro f hf
    have e := (abs_le.mp (floor_pick_payoff cols wc f hH colLower (fun j _ => hf j)
      colBound colPositive)).1
    linarith only [e]

#print axioms floor_pair_drift
end
end Paper01.SingleLog.FloorPairUpdate
