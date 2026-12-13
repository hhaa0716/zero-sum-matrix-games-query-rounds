import W4Paper
namespace Review.Manuscript
open Paper01 Paper01.Adaptive Paper01.PathCollision Paper01.FirstReadNormalForm
open Paper01.ValueQueryModel Paper01.Upper.IntervalSolver Paper01.Upper.OutputMatch
open BinaryReduction.WholeWindow MeasureTheory Bandit Filter Real Complexity
open scoped Classical
noncomputable section
variable {n : ℕ} {D : InputClass} {s Q : ℝ} {t : BinaryReduction.WholeWindow.Task}
variable {Ω : Type}

abbrev History (n : ℕ) := Transcript (Cell n) ℚ
abbrev Test (n : ℕ) := History n → Bool

def cut (z : Test n) : History n → History n
  | [] => []
  | batch::tr => if z (cut z tr) then cut z tr else batch::tr

def freeze (q : Ω → Rule (Cell n) ℚ) (z : Ω → Test n) (w : Ω) : Rule (Cell n) ℚ :=
  fun i tr => if z w (cut (z w) tr) then [] else q w i tr

variable {q : Ω → Rule (Cell n) ℚ} {z : Ω → Test n} {w : Ω} {A : MatrixInput n}
theorem prior (l : ℕ) (h : ∀ j<l, z w (observe q j A w)=false) :
    observe (freeze q z) l A w = observe q l A w ∧
    cut (z w) (observe (freeze q z) l A w) = observe q l A w := by
  induction l with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    obtain ⟨e,b⟩ := ih (fun j hj => h j (by omega))
    have m := h i (Nat.lt_succ_self _)
    have c : freeze q z w i (observe (freeze q z) i A w) = q w i (observe q i A w) := by
      rw [freeze,b,m];simp [e]
    unfold observe at *
    simp only [Paper01.Adaptive.run,c,cut,b,m,Bool.false_eq_true,if_false]
    simp only [e,and_self]

theorem stopped (l : ℕ) (h : ∀ j<l, z w (observe q j A w)=false)
    (yes : z w (observe q l A w)=true) (k : ℕ) (hk : l≤k) :
    cut (z w) (observe (freeze q z) k A w) = observe q l A w ∧
    addresses (observe (freeze q z) k A w) = addresses (observe q l A w) := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨(prior l h).2,congrArg addresses (prior l h).1⟩
  | succ i _ ih =>
    have c : freeze q z w i (observe (freeze q z) i A w) = [] := by rw [freeze,ih.1,yes,if_pos rfl]
    unfold observe at *
    simp only [Paper01.Adaptive.run,c,List.map_nil,cut,ih.1,yes,if_true,addresses,ih.2,List.toFinset_nil,
      Finset.union_empty,and_self]

theorem len (q : Ω → Rule (Cell n) ℚ) (i : ℕ) (A : MatrixInput n) (w : Ω) :
    (observe q i A w).length = i := by
  unfold observe
  induction i with
  | zero => rfl
  | succ i ih => simp only [Paper01.Adaptive.run,List.length_cons,ih]

#print axioms stopped
#print axioms len
end
end Review.Manuscript

