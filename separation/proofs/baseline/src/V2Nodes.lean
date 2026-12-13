import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Extrapolation just beyond the Chebyshev nodes. -/
namespace Matched
open Polynomial Polynomial.Chebyshev Finset Real
noncomputable section

def weight (L : ℕ) (x : ℝ) (i : ℕ) :=
  (Lagrange.basis (range (L+1)) (node L) i).eval x

theorem interp {L : ℕ} (x : ℝ) (P : ℝ[X]) (hd : P.natDegree ≤ L) :
    (∑ i ∈ range (L+1), weight L x i * P.eval (node L i)) = P.eval x := by
  have h : P.degree < ↑(range (L+1)).card := by
    rw [card_range]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast (show P.natDegree < L+1 by omega))
  have eq := congrArg (fun f : ℝ[X] => f.eval x)
    (Lagrange.eq_interpolate (strictAntiOn_node L).injOn h)
  simpa only [Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,weight,mul_comm] using eq.symm

theorem sign {L i : ℕ} {x : ℝ} (hx : 1 < x) (hi : i ≤ L) :
    0 < (-1:ℝ)^i * weight L x i := by
  have ht := inv_pos_of_pos (zero_lt_prod_node_sub_node hi)
  rw [mul_inv, ← inv_pow, inv_neg_one] at ht
  unfold weight Lagrange.basis
  simp only [Lagrange.basisDivisor,eval_prod,eval_mul,eval_sub,eval_C,eval_X]
  rw [prod_mul_distrib,prod_inv_distrib,← mul_assoc]
  exact mul_pos ht (prod_pos fun j _ => sub_pos.mpr
    ((node_mem_Icc (n:=L) (i:=j)).2.trans_lt hx))

theorem variation (L : ℕ) {v : ℝ} (hv : 0 < v) :
    (∑ i ∈ range (L+1), |weight L (cosh v) i|) ≤ exp (L*v) := by
  have hx : 1 < cosh v := (Real.one_lt_cosh (x:=v)).mpr hv.ne'
  have hi := interp (L:=L) (cosh v) (T ℝ (L:ℤ)) (by simp [natDegree_T])
  have eq (i : ℕ) (h : i ∈ range (L+1)) :
      |weight L (cosh v) i| = weight L (cosh v) i * (T ℝ (L:ℤ)).eval (node L i) := by
    have he := mem_range_succ_iff.mp h
    rw [eval_T_real_node (mem_Iic.mpr he),mul_comm,← abs_of_pos (sign hx he)]
    simp [abs_mul]
  rw [sum_congr rfl eq,hi,T_real_cosh,Int.cast_natCast,Real.cosh_eq]
  have hh : exp (-(L*v)) ≤ exp (L*v) := exp_le_exp.mpr (by linarith [show 0 ≤ (L:ℝ)*v by positivity])
  linarith

def stretch (x : ℝ) := 8/(x-1)
def span (x : ℝ) := stretch x*(x+1)
def bias (x s y : ℝ) := stretch x * s * (y-x)

theorem polyMoment (L : ℕ) (x s : ℝ) {k : ℕ} (hk : k ≤ L) :
    (∑ i ∈ range (L+1), weight L x i * (bias x s (node L i))^k) = (0:ℝ)^k := by
  let f : ℝ[X] := C (stretch x*s) * (X - C x)
  have h : (f^k).natDegree ≤ L := by
    rw [natDegree_pow]
    have he : f.natDegree ≤ 1 := by
      apply natDegree_mul_le.trans
      rw [natDegree_C,natDegree_X_sub_C,zero_add]
    exact (Nat.mul_le_mul_left _ he).trans (by simpa)
  have hi := interp x (f^k) h
  simpa [f,bias] using hi

theorem bias_mem {x s y : ℝ} (hx : 1 < x) (hs : 0 < s) (hy : y ∈ Set.Icc (-1:ℝ) 1) :
    -(span x*s) ≤ bias x s y ∧ bias x s y ≤ -8*s := by
  have hp : 0 < stretch x := div_pos (by norm_num) (by linarith)
  have h : stretch x*(x-1) = 8 := div_mul_cancel₀ _ (by linarith)
  unfold bias span
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left hy.1 (mul_pos hp hs).le]
  · nlinarith only [mul_le_mul_of_nonneg_left hy.2 (mul_pos hp hs).le,congrArg (· * s) h]

#print axioms interp
#print axioms variation
#print axioms polyMoment
end
end Matched

