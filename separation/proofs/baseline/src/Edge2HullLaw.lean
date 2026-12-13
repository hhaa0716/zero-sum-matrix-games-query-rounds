import Edge2Fair
import Edge2Marks

namespace Edge2
open Finset
noncomputable section
variable {m n k : ℕ} {s π : ℝ}

def RN (n : ℕ) (s : ℝ) (H : Row m) : Board m n → ℝ :=
  product (fun i => likelihood (fun _ => rowRate s (H i)))
theorem changeBoard (s : ℝ) (H : Row m) (B : Board m n) :
    fair m n B * RN n s H B = given n s H B := by
  unfold fair RN given product
  rw [← prod_mul_distrib]
  exact prod_congr rfl (fun i _ => changeLaw _ _)

theorem rowRN (s : ℝ) (n : ℕ) (b : Bool) :
    E (ordinary n) (fun x => likelihood (fun _ => rowRate s b) x ^ 2) =
      if b then (1 + 256*s^2)^n else 1 := by
  cases b
  · have e (x : Row n) : likelihood (fun _ => rowRate s false) x = 1 := by
      apply prod_eq_one
      intro i _
      cases x i <;> norm_num [rowRate,atom]
    simp only [e,one_pow,Bool.false_eq_true,if_false]
    exact (bitsDist fun _ => halfReg.valid).const _
  · have id : (fun _ : Fin n => rowRate s true) = tilt (2*s/3) univ := by
      funext i; simp [tilt,rowRate,bias];ring
    rw [id,second,card_univ,Fintype.card_fin,if_pos rfl]
    congr 1
    ring

theorem secondBoard (s : ℝ) (n : ℕ) (H : Row m) :
    E (fair m n) (fun B => RN n s H B ^ 2) = ((1+256*s^2)^n)^(hits H).card := by
  let F (i : Fin m) (x : Row n) := likelihood (fun _ => rowRate s (H i)) x ^ 2
  have id : (fun B => RN n s H B ^ 2) = product F := by
    funext B
    unfold RN product F
    exact Finset.prod_pow .. |>.symm
  rw [id,fair,productE]
  simp only [F,rowRN,← prod_filter,prod_const,hits]

def hullError (m n k : ℕ) (s π : ℝ) :=
  Real.sqrt (((1+256*s^2)^n)^k * fairError m n) + m*π/k

theorem hullBound (hs : 0 < s) (hs' : s ≤ 1/32) (hπ : Strict π)
    (hk : 0 < k) (m n : ℕ) :
    E (priorLaw m n s π) (fun B => flag (failed s B)) ≤ hullError m n k s π := by
  apply mixBound hs hs' hπ hk (Real.sqrt_nonneg _)
  intro H hH
  apply Real.le_sqrt_of_sq_le
  have t := transfer (fairDist m n) (changeBoard s H) (failed s)
  rw [secondBoard] at t
  apply t.trans
  exact mul_le_mul (pow_le_pow_right₀ (one_le_pow₀ (by nlinarith [sq_nonneg s])) hH)
    (fairBound hs.le m n) ((fairDist m n).nn fun _ => flag_nn _) (by positivity)

#print axioms hullBound
end
end Edge2
