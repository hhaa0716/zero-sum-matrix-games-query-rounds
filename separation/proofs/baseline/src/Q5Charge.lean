import Q5Tax
import Q5Past

namespace Review
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M r t k K T : ℕ} {X Y I : Type} {q e q' e' c : ℝ}

open Review.Engine
variable {b L P d : ℝ}

namespace Tuning
variable (s : Tuning T)
def price (A : Board n) (F : ℕ → Path n K) (i : Label n)
    (v : Meter t) (w z : ℝ) :=
  w*backup s.d A F i v z + s.tax v (i ∈ hot t A F)

def trial (A : Board n) (F : ℕ → Path n K) (i : Label n)
    (v : Meter t) (w x : ℝ) :=
  w*excess s.d (tally A F i 0 v.start) (tally A F i v.start (t+1)) x 0 false +
    s.tax v (i ∈ hot t A F) + s.low + s.P*shrink s.L

theorem no_goal (A : Board n) (F : ℕ → Path n K) (i : Label n)
    (v : Meter t) (w z : ℝ) (y : v.kept=false) {x : ℝ} (h : x≤1) :
    s.price A F i (v.go (x,false)) w z ≤ s.trial A F i v w x := by
  have r := s.roll v (v.go (x,false))
    (by simp [Meter.go,y,not_lt.mpr h]) (by simp [Meter.go,y,not_lt.mpr h]) (hot_inc (t:=t) A F i)
  have eq : backup s.d A F i (v.go (x,false)) z =
      excess s.d (tally A F i 0 v.start) (tally A F i v.start (t+1)) x 0 false := by
    simp [backup,excess,Meter.go,y,not_lt.mpr h]
  rw [price,trial,eq]
  linarith [mul_nonneg s.pp.le (shrink_pos s.L).le]

theorem reset_risk (w D G z x : ℝ) (wp : 0≤w) (zp : 0≤z) (lo : 1<x) (hi : x≤2)
    (y : Bool) :
    w * excess s.d (D+G) 0 0 z y + feeHigh G w*(2*shrink s.b) ≤
    w * excess s.d D G x 0 false + (if y then 0 else feeHigh G w*mark (3/4<G)) := by
  have r := mul_le_mul_of_nonneg_left (reset_error s.dp.le s.du lo hi zp y (D:=D) (G:=G)) wp
  have a := mul_le_mul_of_nonneg_left s.rare wp
  have d := mul_nonneg wp s.dp.le
  by_cases h : 3/4<G <;> cases y <;>
    simp only [excess,feeHigh,h,mark,if_true,if_false,Bool.false_eq_true] at * <;> linarith

theorem reset (A : Board n) (F : ℕ → Path n K) (i : Label n)
    (v : Meter t) (w z : ℝ) (wp : 0≤w) (zp : 0≤z) (ht : t<T)
    (y : v.kept=false) {x : ℝ} (lo : 1<x) (hi : x≤2) (ok : Bool) :
    let G := tally A F i v.start (t+1)
    s.price A F i (v.go (x,ok)) w z - s.trial A F i v w x ≤
      fee G s.P (feeHigh G w) ok -
      allowance G s.P (feeHigh G w) (batchLoss s.c (t+1-v.start)) s.b s.L := by
  intro G
  let u := v.go (x,ok)
  have start : u.start=t+1 := by simp only [u,Meter.go,y,Bool.false_eq_true,if_false,lo,dif_pos]
  have same : u.kept=ok := by simp only [u,Meter.go,y,Bool.false_eq_true,if_false,lo,dif_pos]
  have yes : 1/4 < G → i ∈ hot (t+1) A F := fun g => mem_filter.mpr
    ⟨mem_univ _,v.start,t+1,Nat.le_succ_of_le v.le,le_rfl,g⟩
  have c := s.tax_reset ht v u start (hot_inc A F i) G yes
  rw [same] at c
  have e := s.reset_risk w (tally A F i 0 v.start) G z x wp zp lo hi ok
  have eq : backup s.d A F i u z = excess s.d (tally A F i 0 v.start+G) 0 0 z ok := by
    have zero : u.cur=0 := by simp only [u,Meter.go,y,Bool.false_eq_true,if_false,lo,dif_pos]
    rw [backup,zero,same,start,tally_add A F i (Nat.zero_le _) (Nat.le_succ_of_le v.le)]
    simp only [G,tally,Ico_self,sum_empty]
  change s.price A F i u w z - _ ≤ _
  rw [price,eq,trial,allowance,fee]
  change _ - (w*excess _ _ G _ _ _+_+_+_) ≤ _
  cases ok <;> simp only [Bool.false_eq_true,if_false,if_true] at c e ⊢ <;> linarith only [c,e]

#print axioms reset
end Tuning
end
end Review

