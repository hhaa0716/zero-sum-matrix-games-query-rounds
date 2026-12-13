import Q5CReview

namespace Review
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M r t k K T : ℕ} {X Y I : Type} {q e q' e' c : ℝ}

open Review.Engine
variable {b L P d : ℝ}

variable {D ℓ l j a : ℕ} {f w z x y H : ℝ} 
namespace Timed

structure Pause (t a : ℕ) where
  r : ℕ
  j : ℕ
  x : ℝ
  born : r<j
  made : j≤t
  lo : 1<x
  hi : x≤2
  delay : t-j≤a

inductive Slot (t a : ℕ)
| ready (v : Meter t)
| wait (v : Pause t a)

def Pause.base (v : Pause t a) : Meter t :=
  ⟨false,v.r,0,v.born.le.trans v.made,zero_le_one⟩

def Slot.base : Slot t a → Meter t
| .ready v => v
| .wait v => v.base

def Slot.kept (v : Slot t a) := v.base.kept
def Slot.risk (d : ℝ) (A : Board n) (F : ℕ → Path n K) (i : Label n) (v : Slot t a) (z : ℝ) :=
  match v with
  | .ready u => if u.kept then finalRisk (tally A F i 0 t) z else backup d A F i u z
  | .wait u => waitRisk (tally A F i 0 u.r) (tally A F i u.r u.j)
      (tally A F i u.j t) u.x d

variable (s : Tuning T)
def reserve (s : Tuning T) (D : ℕ) := 3072*s.c*D^2*s.L
def billed (D : ℕ) (A : Board n) (F : ℕ → Path n K) (i : Label n)
    (v : Slot t a) (w z : ℝ) :=
  w * Slot.risk s.d A F i v z + s.tax v.base (i∈hot t A F)
    - reserve s D*t*mark (i∈hot t A F)
theorem reserve_nn : 0≤reserve s D := by
  have := s.lp;have := s.cp
  unfold reserve;positivity

theorem risk_nn (A : Board n) (F : ℕ → Path n K) (i : Label n) (v : Slot t a) (z : ℝ) :
    0≤Slot.risk s.d A F i v z := by
  cases v with
  | ready v =>
    rw [Slot.risk]
    split
    · exact le_max_left _ _
    exact backup_nn s.dp.le _ _ _ _ _
  | wait v =>
    rw [Slot.risk]
    have := s.dp
    unfold waitRisk;positivity

theorem bill_bound (D : ℕ) (A : Board n) (F : ℕ → Path n K) (i : Label n)
    (v : Slot t a) (w z : ℝ) (ht : t≤T) :
    w*Slot.risk s.d A F i v z + (s.P*mark (v.kept=true ∧ i ∉ hot t A F) -
      (s.high+reserve s D)*T*mark (i ∈ hot t A F)) ≤ billed s D A F i v w z := by
  have le := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht)
    (mul_nonneg (reserve_nn s (D:=D)) (mark_nn (i∈hot t A F)))
  unfold billed Slot.kept
  linarith only [le,s.floor v.base (i∈hot t A F) ht]

theorem bill_origin (D : ℕ) (A : Board n) (F : ℕ → Path n K) (i : Label n)
    (y : Bool) (w z : ℝ) (hw : 0≤w) (hz : 0≤z) :
    billed s D A F i (.ready (Tuning.first y) : Slot 0 a) w z ≤ w*s.d+s.P*mark (y=true) := by
  apply le_trans _ (s.origin A F i y w z hw hz)
  rw [billed,Tuning.price,Nat.cast_zero,mul_zero,zero_mul,sub_zero,Slot.base]
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ hw
  rw [Slot.risk]
  split
  · rename_i g
    rw [backup,excess,if_pos g]
    simp only [finalRisk,tally,Tuning.first,Ico_self,sum_empty]
    exact max_le_max le_rfl (by linarith)
  exact le_rfl

theorem bill_stable (D : ℕ) (A : Board n) (F F' : ℕ → Path n K) (i : Label n)
    (v : Slot t a) (w z : ℝ) (h : ∀ j<t,F' j = F j) :
    billed s D A F' i v w z = billed s D A F i v w z := by
  unfold billed
  rw [hot_equal A h]
  cases v with
  | ready v =>
    rw [Slot.risk,Slot.risk,backup,backup,tally_same A h i 0 t le_rfl,
      tally_same A h i 0 v.start v.le,tally_same A h i v.start t le_rfl]
  | wait v =>
    rw [Slot.risk,Slot.risk,tally_same A h i 0 v.r (v.born.le.trans v.made),
      tally_same A h i v.r v.j v.made,tally_same A h i v.j t le_rfl]

theorem risk_end (A : Board n) (F : ℕ → Path n K) (i : Label n) (v : Slot t a)
    (z : ℝ) (hz : z≤1/8) :
    tally A F i 0 t ≤ Slot.risk s.d A F i v z + 8 := by
  cases v with
  | ready u =>
    rw [Slot.risk]
    split
    · unfold finalRisk
      linarith [le_max_right (0:ℝ) (tally A F i 0 t-z-7)]
    linarith [backup_final s.dp.le A F i u hz]
  | wait u =>
    rw [Slot.risk,tally_add A F i (Nat.zero_le _) u.made,
      tally_add A F i (Nat.zero_le _) u.born.le]
    have r : tally A F i u.r u.j ≤ 3+64*(tally A F i u.r u.j-u.x)^2 := by
      nlinarith [sq_nonneg (tally A F i u.r u.j-u.x-1),sq_nonneg (tally A F i u.r u.j-u.x),u.hi]
    unfold waitRisk
    linarith [s.dp,le_max_right (0:ℝ) (tally A F i 0 u.r),
      le_max_right (0:ℝ) (tally A F i u.j t-3/4)]

#print axioms bill_bound
#print axioms risk_end
end Timed
end
end Review

