import Edge2Tilt
import Edge2Tree
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Edge2
open Finset
open Real (exp)
noncomputable section
variable {n m d : ℕ} {s π ε : ℝ}
def countExcess (s : ℝ) (y : Vec n) (B : Board m n) := ∑ i, excess s y (B i)
def Rare (s ε : ℝ) (d : ℕ) (y : Vec n) (B : Board m n) :=
  heavy d y ∧ countExcess s y B < m*ε/2

theorem oneLaplace {α : Type} [Fintype α] {P : α → ℝ} (h : Dist P) (F : α → Prop)
    (le : ε ≤ E P (fun x => flag (F x))) (_he : 0 ≤ ε) :
    E P (fun x => exp (-flag (F x))) ≤ exp (-5*ε/8) := by
  have b : exp (-1) ≤ 3/8 := by
    rw [Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.exp_one_gt_d9]
  have pt (x : α) : exp (-flag (F x)) ≤ 1 - (5/8)*flag (F x) := by
    by_cases hx : F x
    · rw [flag_yes hx];linarith
    · rw [flag_no hx];simp
  have l := h.mono pt
  rw [E_sub,h.const,E_scale] at l
  apply le_trans _ (Real.add_one_le_exp _)
  linarith

theorem few (hs : 0 < s) (hs' : s ≤ 1/48) (hπ : Strict π)
    (he : 0 < ε) (small : ε ≤ (1/24)^2 / (1+576*s^2)^d) (y : Vec n) (m : ℕ) :
    E (priorLaw m n s π) (fun B => flag (Rare s ε d y B)) ≤ exp (-(m:ℝ)*ε/8) := by
  let P := priorLaw m n s π
  have dp : Dist P := densityDist hs (by linarith) (fun _ => hπ)
  by_cases hy : heavy d y
  · let p := law (bias s) (prior (n:=n) π)
    have hp : Dist p := lawDist hπ (regBias hs (by linarith))
    let f := fun x => exp (-excess s y x)
    have b : E p f ≤ exp (-5*ε/8) :=
      oneLaplace hp (fun x => 1/2+3*s < pay y x) (small.trans (rowChance hs hs' hy hπ)) he.le
    have hprod : E P (product (fun _ => f)) ≤ exp (m*(-5*ε/8)) := by
      change E (product (fun _ : Fin m => p)) _ ≤ _
      rw [productE,prod_const,card_univ,Fintype.card_fin,Real.exp_nat_mul]
      exact pow_le_pow_left₀ (hp.nn fun x => (Real.exp_pos _).le) b _
    have pt (B : Board m n) : flag (Rare s ε d y B) ≤
        exp (m*ε/2)*product (fun _ => f) B := by
      unfold product f
      rw [← Real.exp_sum,← Real.exp_add,sum_neg_distrib]
      by_cases hB : Rare s ε d y B
      · rw [flag_yes hB]
        apply Real.one_le_exp
        exact sub_nonneg.mpr hB.2.le
      · rw [flag_no hB];positivity
    have le := dp.mono pt
    rw [E_scale] at le
    apply (le.trans (mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le)).trans_eq
    rw [← Real.exp_add];congr 1;ring
  · have z : (fun B : Board m n => flag (Rare s ε d y B)) = fun _ => 0 :=
      funext (fun _ => flag_no (fun h => hy h.1))
    rw [z,dp.const];positivity

#print axioms few
end
end Edge2
