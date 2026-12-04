import SingleLog.ScannerSpecialists
import SingleLog.StagePayoffSum

/-! Each physical rectangle microstep changes the wealth of a specialist by
its actual full-board paired gain when awake. Endpoints in consecutive
rectangles inherit the same wealth, even at the final rectangle. -/
namespace Paper01.SingleLog.ScannerMicroGain
open Finset RectangleRun CumulativeScan RoundedTrajectory ScannerSpecialists StagePayoffSum
open scoped Classical
noncomputable section

variable {n T K H M m : ℕ}
variable (rs cs : Fin m → Fin n) (hm : 0 < m) (hT : 1 < T) (hH : 2^M ≤ H)
  (η : ℝ) (z : Ballots n T K H M) (A : Table n)

local notation "scanL" => scanner rs cs hm hT hH η z

/-- Wealth inside the rectangle actually selected on the given board. -/
def atStep (a j : ℕ) : Wealth n T :=
  let s := (scanL).algorithm.stage A a
  trace rs cs hm hT hH η z s (Algorithm.mask ((scanL).algorithm.rectangle s) A) j

local notation "Wstep" => atStep rs cs hm hT hH η z A

theorem at_zero (a : ℕ) : Wstep a 0 = ((scanL).algorithm.stage A a).memory := rfl

theorem at_end (a : ℕ) : Wstep a K = ((scanL).algorithm.stage A (a+1)).memory := rfl

private theorem visible (rect : Finset (Cell n)) (hA : ∀ c, 0 ≤ A c ∧ A c ≤ 1)
    (r c : Copy n T) (inside : (r.1,c.1) ∈ rect) :
    payoff (Algorithm.mask rect A) r c = (A (r.1,c.1) : ℝ) := by
  have hi : (A (r.1,c.1) : ℝ) ≤ 1 := by exact_mod_cast (hA _).2
  have lo : (0 : ℝ) ≤ A (r.1,c.1) := by exact_mod_cast (hA _).1
  simp [payoff, Algorithm.mask, inside, min_eq_right hi, max_eq_right lo]

theorem row_step (hA : ∀ c, 0 ≤ A c ∧ A c ≤ 1) (a : ℕ) (k : Fin K)
    (i : Fin n) (q : Fin T) :
    (Wstep a (k.val+1)).row (i,q) = (Wstep a k.val).row (i,q) *
      (1 + η * (if i ∈ (scanL).algorithm.rows ((scanL).algorithm.stage A a) ∧ q.val ≠ a then
        rowDiff A ((scanL).selections A a) i k else 0)) := by
  let s := (scanL).algorithm.stage A a
  let rect := (scanL).algorithm.rectangle s
  let board := Algorithm.mask rect A
  let win := chosen rs cs hm hT hH η z s board k
  have pair : (win.1.1,win.2.1) ∈ rect := inside rs cs hm hT hH η z A a k
  apply congrArg (fun e : ℝ => (Wstep a k.val).row (i,q) * (1+η*e))
  change (if (i,q) ∈ active ((scanL).algorithm.rows s) s.time then
    payoff board (i,q) win.2 - payoff board win.1 win.2 else 0) =
      (if i ∈ (scanL).algorithm.rows s ∧ q.val ≠ a then
        rowDiff A ((scanL).selections A a) i k else 0)
  simp only [mem_active, show s.time = a from (scanL).stage_time A a]
  by_cases on : i ∈ (scanL).algorithm.rows s ∧ q.val ≠ a
  · simp only [if_pos on]
    have dev : (i,win.2.1) ∈ rect := mem_product.mpr ⟨on.1, (mem_product.mp pair).2⟩
    rw [visible A rect hA (i,q) win.2 dev, visible A rect hA win.1 win.2 pair]
    rfl
  · simp only [if_neg on]

theorem col_step (hA : ∀ c, 0 ≤ A c ∧ A c ≤ 1) (a : ℕ) (k : Fin K)
    (i : Fin n) (q : Fin T) :
    (Wstep a (k.val+1)).col (i,q) = (Wstep a k.val).col (i,q) *
      (1 + η * (if i ∈ (scanL).algorithm.cols ((scanL).algorithm.stage A a) ∧ q.val ≠ a then
        colDiff A ((scanL).selections A a) i k else 0)) := by
  let s := (scanL).algorithm.stage A a
  let rect := (scanL).algorithm.rectangle s
  let board := Algorithm.mask rect A
  let win := chosen rs cs hm hT hH η z s board k
  have pair : (win.1.1,win.2.1) ∈ rect := inside rs cs hm hT hH η z A a k
  apply congrArg (fun e : ℝ => (Wstep a k.val).col (i,q) * (1+η*e))
  change (if (i,q) ∈ active ((scanL).algorithm.cols s) s.time then
    (1-payoff board win.1 (i,q)) - (1-payoff board win.1 win.2) else 0) =
      (if i ∈ (scanL).algorithm.cols s ∧ q.val ≠ a then
        colDiff A ((scanL).selections A a) i k else 0)
  simp only [mem_active, show s.time = a from (scanL).stage_time A a]
  by_cases on : i ∈ (scanL).algorithm.cols s ∧ q.val ≠ a
  · simp only [if_pos on]
    have dev : (win.1.1,i) ∈ rect := mem_product.mpr ⟨(mem_product.mp pair).1, on.1⟩
    rw [visible A rect hA win.1 (i,q) dev, visible A rect hA win.1 win.2 pair]
    change (1 - (A (win.1.1,i):ℝ)) - (1 - (A (win.1.1,win.2.1):ℝ)) = _
    unfold colDiff
    change _ = (A (win.1.1,win.2.1):ℝ) - A (win.1.1,i)
    ring
  · simp only [if_neg on]

private theorem phase_valid (hη : 0 ≤ η ∧ η ≤ 1/2) (a j : ℕ)
    (h0 : valid (a*K) (Wstep a 0)) : valid (a*K+j) (Wstep a j) := by
  induction j with
  | zero => simpa using h0
  | succ j ih =>
    let s := (scanL).algorithm.stage A a
    let B := Algorithm.mask ((scanL).algorithm.rectangle s) A
    have eq : s.time*K+j = a*K+j := by rw [show s.time=a from (scanL).stage_time A a]
    have h := step_valid hH (controller rs cs hm hT s B) hη (s.time*K+j) (Wstep a j)
      (stageTape z s.time j) (eq.symm ▸ ih)
    change valid (s.time*K+j+1) (Wstep a (j+1)) at h
    simpa only [show s.time=a from (scanL).stage_time A a, Nat.add_assoc] using h

/-- Every copy stays positive, on both sides and at every microstep. -/
theorem valid_atStep (hη : 0 ≤ η ∧ η ≤ 1/2) (a j : ℕ) :
    valid (a*K+j) (Wstep a j) := by
  apply phase_valid rs cs hm hT hH η z A hη
  induction a with
  | zero => simp [atStep, Algorithm.stage, Local.algorithm, scanner, trace, micro, valid, inRange]
  | succ a ih =>
    have H := phase_valid rs cs hm hT hH η z A hη a K ih
    rwa [Nat.succ_mul, at_zero, ← at_end rs cs hm hT hH η z A a]

#print axioms row_step
#print axioms col_step
#print axioms valid_atStep
end
end Paper01.SingleLog.ScannerMicroGain
