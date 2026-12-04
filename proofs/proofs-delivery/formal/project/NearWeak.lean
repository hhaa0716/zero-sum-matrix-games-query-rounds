import NearBoards
import NearModel

/-! Weak hidden-column matrices. A zero column fixes the security level
at zero. All other columns belong to one of the r marked rows, so a small
gap or regret forces most column probability onto the terminal column. -/

namespace Paper01.NearBoards

open Finset HiddenPath HiddenPath.Search
open Paper01.Upper IntervalSolver

variable {n r : ℕ} {t : ℕ → ℕ} [NeZero n]

theorem weak_terminal (h : Thresholds n r t) (row col : Equiv.Perm (Fin n)) (i : Fin n) :
    board r t row col false i (col 0) = 0 := by
  have no : ¬ ((row.symm i).val < r ∧ t ((row.symm i).val+1) ≤ 0 ∧ 0 < t (row.symm i).val) := by
    rintro ⟨hr,hl,_⟩
    have g := h.mono (show (row.symm i).val+1 ≤ r by omega) le_rfl
    rw [h.last] at g
    omega
  rw [board_eq]
  apply if_neg
  rintro (p | ⟨e,_⟩)
  · exact no (by simpa only [Equiv.symm_apply_apply, Fin.val_zero] using p)
  · cases e

theorem weak_value (h : Thresholds n r t) (row col : Equiv.Perm (Fin n)) :
    HasValue (board r t row col false) 0 := by
  refine ⟨point 0,point (col 0),?_,?_⟩
  · intro j
    rw [payoff_point]
    exact (unit r t row col false 0 j).1
  · intro i
    rw [payoff_point,weak_terminal h]

private def marked (h : Thresholds n r t) (row : Equiv.Perm (Fin n)) (a : Fin r) : Fin n :=
  row ⟨a.val,a.isLt.trans_le h.fit⟩

private theorem covered (h : Thresholds n r t) (row col : Equiv.Perm (Fin n)) (j : Fin n)
    (hj : j ≠ col 0) : ∃ a : Fin r, board r t row col false (marked h row a) j = 1 := by
  have nonzero : 0 < (col.symm j).val := by
    by_contra! hn
    have e : col.symm j = 0 := Fin.ext (by simpa using hn)
    exact hj (by simpa using congrArg col e)
  obtain ⟨a,lower,upper⟩ := h.layer (q := (col.symm j).val) (by rw [h.last]; omega) (col.symm j).isLt
  exact ⟨a,by simp [board_eq, marked, a.isLt, lower, upper]⟩

/-- Summing the r marked-row payoff bounds counts all mass outside the
single hidden column. No restriction is placed on the candidate distribution. -/
theorem terminal_of_rows (h : Thresholds n r t) (row col : Equiv.Perm (Fin n)) (s : ℝ)
    (y : Mixed (Fin n))
    (hr : ∀ i, Search.mean y (fun j => (board r t row col false i j:ℝ)) ≤ s) :
    1-(r:ℝ)*s ≤ y.weight (col 0) := by
  let term (j : Fin n) (a : Fin r) := y.weight j * (board r t row col false (marked h row a) j : ℝ)
  have pos (j : Fin n) (a : Fin r) : 0 ≤ term j a := mul_nonneg (y.nonneg j)
    (by exact_mod_cast (unit r t row col false (marked h row a) j).1)
  have dominates (j : Fin n) : (if j = col 0 then 0 else y.weight j) ≤ ∑ a : Fin r, term j a := by
    split_ifs with e
    · exact sum_nonneg (fun a _ => pos j a)
    · obtain ⟨a,ha⟩ := covered h row col j e
      have inc := Finset.single_le_sum (f := term j) (fun b _ => pos j b) (mem_univ a)
      simpa only [term,ha,Rat.cast_one,mul_one] using inc
  have counted (j : Fin n) : (if j = col 0 then 0 else y.weight j) =
      y.weight j - (if j = col 0 then y.weight j else 0) := by split <;> simp_all
  have total : 1-y.weight (col 0) ≤ (r:ℝ)*s := by
    calc
      _ = ∑ j, (if j = col 0 then 0 else y.weight j) := by
        simp [counted,sum_sub_distrib,y.total]
      _ ≤ ∑ j, ∑ a : Fin r, term j a := sum_le_sum (fun j _ => dominates j)
      _ = ∑ a : Fin r, ∑ j, term j a := sum_comm
      _ ≤ ∑ _a : Fin r, s := sum_le_sum (fun a _ => hr (marked h row a))
      _ = _ := by simp
  linarith

theorem gap_mass (h : Thresholds n r t) (row col : Equiv.Perm (Fin n)) (s : ℝ)
    (x y : Mixed (Fin n)) (good : NearModel.Good (board r t row col false) s .gap (x,y)) :
    1-(r:ℝ)*s ≤ y.weight (col 0) := by
  let A := fun i j => (board r t row col false i j : ℝ)
  let X := OutputMatch.upperModelStrategy x
  let Y := OutputMatch.upperModelStrategy y
  let high := univ.sup' univ_nonempty (fun i => IntervalSolver.mean Y (A i))
  let low := univ.inf' univ_nonempty (fun j => IntervalSolver.mean X (fun i => A i j))
  change high - low ≤ s at good
  have lowBound : low ≤ 0 := by
    have L := inf'_le (fun j => IntervalSolver.mean X (fun i => A i j)) (mem_univ (col 0))
    have z : IntervalSolver.mean X (fun i => A i (col 0)) = 0 := by
      simp [IntervalSolver.mean,A,weak_terminal h]
    exact L.trans_eq z
  apply terminal_of_rows h row col s y
  intro i
  change IntervalSolver.mean Y (A i) ≤ s
  have upper : IntervalSolver.mean Y (A i) ≤ high :=
    le_sup' (fun j => IntervalSolver.mean Y (A j)) (mem_univ i)
  linarith

theorem ordinary_mass (h : Thresholds n r t) (row col : Equiv.Perm (Fin n)) (s : ℝ)
    (x y : Mixed (Fin n)) (good : NearModel.Good (board r t row col false) s .ordinary (x,y)) :
    1-2*(r:ℝ)*s ≤ y.weight (col 0) := by
  let A := fun i j => (board r t row col false i j : ℝ)
  change OrdinaryNash A x y s at good
  obtain ⟨rowBound,colBound⟩ := good
  have z : Search.mean x (fun i => A i (col 0)) = 0 := by simp [Search.mean,A,weak_terminal h]
  have hterm := colBound (col 0)
  rw [z] at hterm
  have hmass := terminal_of_rows h row col (2*s) y (fun i => by
    change Search.mean y (A i) ≤ 2*s
    linarith [rowBound i])
  linarith

#print axioms weak_value
#print axioms gap_mass
#print axioms ordinary_mass
end Paper01.NearBoards
