import R5Regular

namespace PublicRounds
open Edge2 hiding mean avg
open Edge2.Advice Finset Real MeasureTheory Paper01 Paper01.Adaptive Paper01.PathCollision
open Paper01.ValueQueryModel Paper01.FirstReadNormalForm Paper01.Upper.IntervalSolver
open Paper01.FrontBitPay
open scoped Classical
noncomputable section
variable {n N h l m L d K R : ℕ} {s q a : ℝ}

open FrontEncoding FrontGame

variable (xr : FrontPay.RowLabel h l → Fin (m^(l+1))) (dig : Fin h → Word l m)

theorem exact_lower (hh : 0<h) :
    ∃ x : Mix (Fin (dimension h l m)),
      lower (arr (board true xr dig)) x (1/2+1/(2*(h:ℝ)*FrontPay.count h l)) := by
  let P := FrontPay.count h l
  have hp : 0 < (P:ℝ) := by unfold P FrontPay.count; positivity
  have card : Fintype.card (FrontPay.RowLabel h l) = P := by simp [FrontPay.RowLabel,P,FrontPay.count]
  let u : Mix (FrontPay.RowLabel h l) := ⟨fun _ => 1/(P:ℝ), fun _ => by dsimp;positivity,by
    simp only [sum_const,card_univ,card,nsmul_eq_mul,one_div,mul_inv_cancel₀ hp.ne']⟩
  let rep := fun r => rowIndex r (xr r)
  refine ⟨push rep u, fun j => ?_⟩
  change _ ≤ E (send rep u.val) (fun i => arr (board true xr dig) i j)
  rw [sendE]
  have e := congrArg (fun q : ℚ => (q:ℝ)) (FrontPay.strong_sum (h:=h) (colTag dig j))
  simp only [Rat.cast_sum,Rat.cast_div,Rat.cast_one,Rat.cast_natCast] at e
  have sum : (∑ r : FrontPay.RowLabel h l, arr (board true xr dig) (rep r) j) =
      ((P:ℝ)+1/h)/2 := by
    simp only [arr,rep,board,row_representative,FrontPay.pay,Rat.cast_div,Rat.cast_add,Rat.cast_one,
      Rat.cast_ofNat,←sum_div,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,e,card]
  unfold E
  simp only [u,←mul_sum,sum]
  change 1/2+1/(2*(h:ℝ)*P) ≤ _
  apply le_of_eq
  field_simp

theorem terminal (hh : 0<h) (x : Mix (Fin (dimension h l m)))
    (good : lower (arr (board true xr dig)) x (1/2+1/(2*(h:ℝ)*FrontPay.count h l)-s)) :
    1/(FrontPay.count h l:ℝ)-2*h*s ≤
      x.val (rowIndex (.inl (Fin.last h)) (xr (.inl (Fin.last h)))) := by
  let t := fun p => colIndex p (dig p)
  let last := rowIndex (.inl (Fin.last h)) (xr (.inl (Fin.last h)))
  let A := arr (board true xr dig)
  have col (i) :
      (∑ p:Fin h, A i (t p)) = ((h:ℝ)+(if i=last then 1 else 0))/2 := by
    have e := congrArg (fun q : ℚ => (q:ℝ)) (FrontPay.strong_terminal_sum hh (r:=rowTag xr i))
    simp only [Rat.cast_sum,FrontPay.hit,rowTag_eq_iff] at e
    simp only [A,t,arr,board,terminal_representative,FrontPay.pay,Rat.cast_div,Rat.cast_add,Rat.cast_one,
      Rat.cast_ofNat,←sum_div,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,e,Fintype.card_fin]
    unfold last
    split <;> simp
  have avg : (∑ p:Fin h, mean x (fun i => A i (t p))) = ((h:ℝ)+x.val last)/2 := by
    unfold mean
    rw [sum_comm]
    simp only [←mul_sum,col]
    simp [←mul_div_assoc,←sum_div,mul_add,sum_add_distrib,←sum_mul,x.property.2,mul_ite]
  have a := sum_le_sum (s:=univ) (fun p _ => good (t p))
  rw [avg] at a
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin] at a
  have cp : 0 < (FrontPay.count h l:ℝ) := by unfold FrontPay.count; positivity
  have id : (h:ℝ)*(1/2+1/(2*(h:ℝ)*FrontPay.count h l)-s) =
      (h:ℝ)/2+1/(2*(FrontPay.count h l:ℝ))-(h:ℝ)*s := by field_simp
  rw [id] at a
  change _ ≤ x.val last
  have eq : 1/(FrontPay.count h l:ℝ) = 2*(1/(2*(FrontPay.count h l:ℝ))) := by ring
  rw [eq]
  linarith

#print axioms exact_lower
#print axioms terminal
end
end PublicRounds

