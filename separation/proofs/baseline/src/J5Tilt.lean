import J5Potential

namespace Matched.Center
open Finset Real Posterior
noncomputable section
variable {n q : ℕ} {S : Finset (Cell n)} {θ r x b σ : ℝ} {i : Fin n} {v : Row n} {c : Cell n}

open Unified.ComplexBound
namespace Node
variable {D : Node n} {j : Fin n}

def slope0 (D : Node n) (θ : ℝ) (j : Fin n) := D.U j * coef θ (D.w θ 0 j)
theorem term0 (h : 0 < D.term θ 0 j) (x : ℝ) :
    D.term θ x j = D.term θ 0 j * (1+x*D.slope0 θ j) := by
  rw [slope0, mul_add,mul_one,←mul_assoc x, mul_left_comm _ _ (coef _ _), comp h]
  simp only [term,y,z];ring

theorem Ready.mass0 (R : D.Ready i S) (H : Scale θ r) (x : ℝ) :
    D.mass θ x = D.mass θ 0 * endpoint univ (D.slope0 θ) x := by
  unfold Node.mass Unified.ComplexBound.endpoint
  rw [mul_assoc,← prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun j _ => term0 (R.pos H (by simpa using H.radius.le : |(0:ℝ)| ≤ r) j).1 x

theorem tilted (h : 0 < D.term θ 0 j) (x : ℝ) :
    D.w θ x j = nextW θ (D.w θ 0 j) (D.U j*x) := by
  have e : D.y x j = D.y 0 j * (1+D.U j*x) := by simp [y]
  have f : D.term θ x j = D.term θ 0 j * (1+coef θ (D.w θ 0 j)*(D.U j*x)) := by
    rw [term0 h,slope0];ring
  unfold nextW
  rw [w,e,f]
  simp only [w,div_eq_mul_inv,mul_inv_rev]
  ring

theorem Ready.coeff (R : D.Ready i S) (H : Scale θ r) (j : Fin n) :
    |D.slope0 θ j| ≤ 1 := by
  have h0 := R.pos H (by simpa using H.radius.le : |(0:ℝ)| ≤ r) j
  rw [slope0,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (R.uu j)).trans
    (coef_bound H.pos H.small h0.2).1

theorem Ready.square (R : D.Ready i S) (H : Scale θ r) (hx : |x| ≤ r) (j : Fin n) :
    (D.slope0 θ j)^2 ≤ 32*pot θ (D.w θ x j) + 32*r^2*θ^2 := by
  have h0 := R.pos H (by simpa using H.radius.le : |(0:ℝ)| ≤ r) j
  have small : |D.U j*x| ≤ r := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg x) (R.uu j)).trans hx
  have drift := (kernel H.pos H.small h0.2 small H.short).2.2.1
  rw [←tilted h0.1 x] at drift
  let a := |D.w θ 0 j - θ|
  let d := |D.w θ x j - θ|
  have e : a ≤ d + 2*r*D.w θ 0 j := by
    exact (abs_sub_le _ (D.w θ x j) _).trans (by rw [abs_sub_comm,add_comm];exact add_le_add le_rfl drift)
  have f : D.w θ 0 j ≤ θ + a := by unfold a;linarith [le_abs_self (D.w θ 0 j - θ)]
  have g : a ≤ 4/3*d + 8/3*r*θ := by
    have hh := mul_le_mul_of_nonneg_left f H.radius.le
    have ha := mul_le_mul_of_nonneg_right H.short (show 0 ≤ a from abs_nonneg _)
    linarith
  have ab : |D.slope0 θ j| ≤ 2*d + 4*r*θ := by
    have eq : coef θ (D.w θ 0 j) = (D.w θ 0 j - θ) * (1-F θ) := by
      have z := centered H.small
      unfold coef at *
      linarith
    rw [slope0,abs_mul,eq,abs_mul]
    have hb : |1-F θ| ≤ 4/3 := by
      obtain ⟨p,l⟩ := F_bound H.pos H.small
      rw [abs_le];constructor <;>linarith
    calc
      _ ≤ a*(4/3) := (mul_le_of_le_one_left (by positivity) (R.uu j)).trans
        (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
      _ ≤ _ := by nlinarith [show 0 ≤ d from abs_nonneg _, mul_pos H.radius H.pos]
  have sp : d^2 ≤ 4*pot θ (D.w θ x j) := by
    rw [show d^2 = _ from sq_abs (D.w θ x j - θ)]
    exact spread H.pos (by linarith [H.small]) (R.pos H hx j).2
  have sq := pow_le_pow_left₀ (abs_nonneg _) ab 2
  rw [sq_abs] at sq
  nlinarith only [sq,sp,sq_nonneg (2*d-4*r*θ)]

theorem Ready.tail (R : D.Ready i S) (H : Scale θ r) (hx : |x| ≤ r) (q : ℕ) :
    D.mass θ x * exp (2*r^2*∑ j, (D.slope0 θ j)^2) ≤ D.cap θ r x q := by
  apply mul_le_mul_of_nonneg_left _ (R.mass H hx)
  apply exp_le_exp.mpr
  have h := sum_le_sum (s:=univ) (fun j _ => R.square H hx j)
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have non : 0 ≤ (q:ℝ)*(64*r^2)*(16*r^2*θ) := by have := H.pos; positivity
  unfold cost total
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*r^2),non]

#print axioms Ready.tail
end Node
end
end Matched.Center