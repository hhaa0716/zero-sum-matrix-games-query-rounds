import FrontierPay
import NearModel

/-! A search solver that succeeds on the strong board places positive mass on
the final hidden row, even if it never estimates the value. -/
namespace FrontPay
open Finset Paper01.Upper.IntervalSolver
noncomputable section

theorem strong_terminal_sum {h l : ℕ} (hh : 0<h) (r : Option (RowLabel h l)) :
    ∑ p : Fin h, signed true r (some (p,none)) = hit r (.inl (Fin.last h)) := by
  let f (z : Fin (h+1)) := hit r (.inl z)
  have tel : f 0 + (∑ p : Fin h, f p.succ) =
      (∑ p : Fin h, f p.castSucc) + f (Fin.last h) :=
    (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
  have baseTotal : (∑ _p : Fin h, base r) = hit r (.inl 0) := by
    simp [base]; field_simp
  simp only [signed,gate,true_or,ite_true,sum_add_distrib,sum_sub_distrib,baseTotal]
  dsimp [f] at tel
  linarith

private theorem sum_mean {P I : Type*} [Fintype P] [Fintype I] (x : Mix I) (f : P → I → ℝ) :
    ∑ p, mean x (f p) = mean x (fun i => ∑ p, f p i) := by
  unfold mean
  simp_rw [mul_sum]
  exact sum_comm

theorem strategy_mass {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    {h l : ℕ} (hh : 0<h)
    (rows : I → Option (RowLabel h l)) (cols : J → Option (ColLabel h l))
    (represent : RowLabel h l → I) (term : Fin h → J)
    (hr : ∀ a, rows (represent a) = some a) (hc : ∀ p, cols (term p) = some (p,none))
    (last : I) (hLast : ∀ i, rows i = some (.inl (Fin.last h)) ↔ i=last)
    (x : Mix I) (y : Mix J) (s : ℝ)
    (good : fullGap (fun i j => (pay true (rows i) (cols j) : ℝ)) x y ≤ s) :
    1/(count h l : ℝ) - 2*h*s ≤ x.val last := by
  classical
  let A := fun i j => (pay true (rows i) (cols j) : ℝ)
  let high := univ.sup' univ_nonempty (fun i => mean y (A i))
  let low := univ.inf' univ_nonempty (fun j => mean x (fun i => A i j))
  change high-low ≤ s at good
  have cp : 0 < (count h l:ℝ) := by unfold count; positivity
  have hp : 0 < (h:ℝ) := by positivity
  have card : Fintype.card (RowLabel h l) = count h l := by simp [RowLabel,count]
  have row_sum (j : J) :
      (∑ r : RowLabel h l, A (represent r) j) = ((count h l:ℝ)+1/h)/2 := by
    have e := congrArg (fun q : ℚ => (q:ℝ)) (strong_sum (cols j))
    simp only [Rat.cast_sum,Rat.cast_div,Rat.cast_one,Rat.cast_natCast] at e
    simp only [A,hr,pay,Rat.cast_div,Rat.cast_add,Rat.cast_one,Rat.cast_ofNat,
      ← sum_div,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,e,card]
  have hi_raw := sum_le_sum (s:=univ)
      (fun (r:RowLabel h l) _ => le_sup' (fun i => mean y (A i)) (mem_univ (represent r)))
  change (∑ r : RowLabel h l, mean y (A (represent r))) ≤ ∑ _r : RowLabel h l, high at hi_raw
  rw [sum_mean y (fun r => A (represent r))] at hi_raw
  simp only [row_sum,mean_const,sum_const,card_univ,nsmul_eq_mul,card] at hi_raw
  have col_sum (i : I) :
      (∑ p:Fin h, A i (term p)) = ((h:ℝ)+(if i=last then 1 else 0))/2 := by
    have e := congrArg (fun q : ℚ => (q:ℝ)) (strong_terminal_sum hh (r:=rows i))
    simp only [Rat.cast_sum,hit,hLast] at e
    simp only [A,hc,pay,Rat.cast_div,Rat.cast_add,Rat.cast_one,Rat.cast_ofNat,
      ← sum_div,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,e,Fintype.card_fin]
    split <;> simp
  have lo_raw := sum_le_sum (s:=univ)
      (fun (p:Fin h) _ => inf'_le (fun j => mean x (fun i => A i j)) (mem_univ (term p)))
  change (∑ _p : Fin h, low) ≤ ∑ p : Fin h, mean x (fun i => A i (term p)) at lo_raw
  rw [sum_mean x (fun p i => A i (term p))] at lo_raw
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,col_sum] at lo_raw
  have avg : mean x (fun i => ((h:ℝ)+(if i=last then 1 else 0))/2) =
      ((h:ℝ)+x.val last)/2 := by
    simp [mean,← mul_div_assoc,← sum_div,mul_add,sum_add_distrib,← sum_mul,x.property.2,mul_ite]
  rw [avg] at lo_raw
  have high_level : 1/2+1/(2*(h:ℝ)*(count h l)) ≤ high := by
    apply (le_of_mul_le_mul_left (a:=(count h l:ℝ)) (b:=_) (c:=_) ?_ cp)
    calc
      (count h l:ℝ)*(1/2+1/(2*(h:ℝ)*count h l)) = ((count h l:ℝ)+1/h)/2 := by field_simp
      _ ≤ _ := hi_raw
  have low_level : 1/2+1/(2*(h:ℝ)*(count h l))-s ≤ low := by linarith
  have m := mul_le_mul_of_nonneg_left low_level hp.le
  have identity : (h:ℝ)*(1/2+1/(2*(h:ℝ)*(count h l))-s) =
      (h:ℝ)/2+1/(2*(count h l))-(h:ℝ)*s := by field_simp
  rw [identity] at m
  have eq : 1/(count h l:ℝ) = 2*(1/(2*(count h l:ℝ))) := by ring
  rw [eq]
  linarith

end
end FrontPay
