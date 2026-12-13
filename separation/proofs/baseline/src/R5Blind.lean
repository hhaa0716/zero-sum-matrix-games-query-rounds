import R5Survive

namespace RoundBudget
open Matched Real Finset Paper01 Paper01.FirstReadNormalForm Paper01.Adaptive
open scoped Classical
noncomputable section
variable {n R : ℕ} {s p q : ℝ}

variable {r z k t j : ℕ} {d : ℝ}
variable (C : Fin n → Fin r → Fin z) (I : Fin r → Fin n) (W : Fin r → Fin z)

open BinaryReduction.WholeWindow Paper01.Upper.IntervalSolver Paper01.Upper.OutputMatch
variable [NeZero n] [NeZero z] {task : Task}


def flavor : Task → Bool → Bool
  | .gap,_ => false
  | _,u => u

def testCase (L : Fin r) (task : Task) (u : Bool) :=
  paint (boardAt C I W L (flavor task u))

omit [NeZero z] in
theorem same_guess (L : Fin r) (leaf : largeLeaf C 1)
    (sep : (r:ℝ)*s < 1) (v : ℝ) :
    ¬(Good (matrix (testCase C I W L .value false)) s .value v ∧
     Good (matrix (testCase C I W L .value true)) s .value v) := by
  rintro ⟨a,b⟩
  simp only [Good,NearModel.Good,sameTable,testCase,flavor,boardAt,Bool.false_eq_true,if_false,if_true] at a b
  have rp : 0 < (r:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt L.isLt
  have lt : s < 1/(r:ℝ) := (lt_div_iff₀ rp).mpr (by linarith)
  have x := weak_zero C I W leaf
  have y := strong_one C I W L
  unfold value at x y
  linarith only [lt,x,y,(abs_le.mp a).2,(abs_le.mp b).1]

def simWin (ask : RuleB n) (R : ℕ) (L : Fin r) (s : ℝ) (task : Task)
    (out : Hist n → Output task n) (u : Bool) :=
  flag (Good (matrix (testCase C I W L task u)) s task (out (pathAt C I W ask R)))

theorem blind (ask : RuleB n) (L : Fin r) (hL : L.val+1=r) (leaf : largeLeaf C 1)
    (sep : (r:ℝ)*s < 1) (tail : 2 ≤ (1-r*s)*z) (hR : R<2*r)
    (out : Hist n → Output task n) :
    avg (fun I W => simWin C I W ask R L s task out false +
                    simWin C I W ask R L s task out true) ≤ 1 := by
  rw [←avg_const (n:=n) (z:=z) (r:=r) 1]
  cases task with
  | value =>
    apply avg_le
    intro I W
    have h := same_guess C I W L leaf sep (out (pathAt C I W ask R))
    unfold simWin flag; split_ifs <;> norm_num
    exact (h ⟨by assumption,by assumption⟩).elim
  | both =>
    apply avg_le
    intro I W
    have h := same_guess C I W L leaf sep (out (pathAt C I W ask R)).1
    unfold simWin flag
    split_ifs with a b <;> norm_num
    exact h ⟨a.1,b.1⟩
  | gap =>
    apply avg_digit L
    intro I W
    let y := upperModelStrategy (out (pathAt C I W ask R)).2
    let f (a : Fin z) := simWin C I (Function.update W L a) ask R L s .gap out false
    have step (a : Fin z) : (1-r*s)*f a ≤ weightLive C (Function.update W L a) y := by
      unfold f simWin flag
      rw [path_digit C I W ask L a (by omega)]
      split
      · rename_i win
        rw [mul_one]
        exact tail_mass C I _ leaf L hL y (Edge2.gapSecure _ (upperModelStrategy
          (out (pathAt C I W ask R)).1) y win)
      rw [mul_zero]
      exact sum_nonneg fun b _ => by split <;> first | exact y.property.1 b | exact le_rfl
    have e := (sum_le_sum (s:=univ) (fun a _ => step a)).trans (tail_digit C W L y)
    rw [←mul_sum] at e
    change (z:ℝ)⁻¹*(∑ a, (f a+f a)) ≤ 1
    rw [sum_add_distrib,inv_mul_le_iff₀ (show 0 < (z:ℝ) by exact_mod_cast NeZero.pos z)]
    apply le_of_mul_le_mul_left _ (by linarith : 0<1-r*s)
    linarith only [e,tail]

#print axioms same_guess
#print axioms blind

end
end RoundBudget

