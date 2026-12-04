import NearModel

/-! Binary payoff boards witnessing the impossibility of zero-batch algorithms. -/
namespace Paper01.FrontCoarsePay

open Finset ValueQueryModel Upper Upper.IntervalSolver

def rowBoard {n : ℕ} (p : Fin n) : MatrixInput n := fun i _ => if i = p then 1 else 0

theorem row_binary {n : ℕ} (p : Fin n) : NearModel.Binary (rowBoard p) := by
  intro i j
  by_cases h : i = p <;> simp [rowBoard,h]

theorem row_weight {n : ℕ} [NeZero n] (p : Fin n) (x y : HiddenPath.Search.Mixed (Fin n))
    {s : ℝ} (ok : NearModel.Good (rowBoard p) s .gap (x,y)) : 1-s ≤ x.weight p := by
  let A := fun i j => (rowBoard p i j : ℝ)
  let X := OutputMatch.upperModelStrategy x
  let Y := OutputMatch.upperModelStrategy y
  have win : fullGap A X Y ≤ s := ok
  have best := le_sup' (s := (univ : Finset (Fin n))) (f := fun i => mean Y (A i)) (mem_univ p)
  have worst := inf'_le (s := (univ : Finset (Fin n))) (f := fun j => mean X (fun i => A i j)) (mem_univ p)
  have entry (i j : Fin n) : A i j = if i=p then (1:ℝ) else 0 := by
    by_cases h : i=p <;> simp [A,rowBoard,h]
  have marked : mean Y (A p) = 1 := by
    rw [show A p = fun _ => 1 by funext j; simp [entry]]
    exact mean_const Y 1
  have selected : mean X (fun i => A i p) = x.weight p := by
    classical
    simp [X,entry,OutputMatch.upperModelStrategy,mean,mul_ite]
  rw [marked] at best
  rw [selected] at worst
  unfold fullGap at win
  linarith

def constBoard (n : ℕ) (b : Bool) : MatrixInput n := fun _ _ => if b then 1 else 0

theorem const_binary (n : ℕ) (b : Bool) : NearModel.Binary (constBoard n b) := by
  cases b <;> intro i j <;> simp [constBoard]

theorem const_value (n : ℕ) [NeZero n] (b : Bool) :
    gameValue (fun i j => (constBoard n b i j : ℝ)) = if b then 1 else 0 := by
  let z : Mix (Fin n) := ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩
  have eq (c : ℝ) : gameValue (fun (_ _ : Fin n) => c) = c := by
    have hl : lower (fun (_ _ : Fin n) => c) z c := fun _ => (mean_const z c).ge
    have hu : upper (fun (_ _ : Fin n) => c) z c := fun _ => (mean_const z c).le
    exact (bounds_value hl hu).2.antisymm (bounds_value hl hu).1
  cases b <;> simp [constBoard,eq]

theorem value_separate {n : ℕ} [NeZero n] {s v : ℝ} (hs : s < 1)
    (zero : NearModel.Good (constBoard n false) (s/2) .value v)
    (one : NearModel.Good (constBoard n true) (s/2) .value v) : False := by
  change |v-gameValue _| ≤ s/2 at zero one
  rw [const_value] at zero one
  simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at zero
  simp only [↓reduceIte] at one
  linarith only [hs,(abs_le.mp zero).2,(abs_le.mp one).1]

end Paper01.FrontCoarsePay
