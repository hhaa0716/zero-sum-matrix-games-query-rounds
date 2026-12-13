import Q5Comparator
import M5Interface

namespace Review
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M r t k K T : ℕ} {X Y I : Type} {q e q' e' c : ℝ}

open Review.Engine
variable {b L P d : ℝ}

structure Meter (t : ℕ) where
  kept : Bool
  start : ℕ
  cur : ℝ
  le : start ≤ t
  guard : cur ≤ 1

def Meter.go (v : Meter t) (x : ℝ × Bool) : Meter (t+1) :=
  if v.kept then ⟨true,v.start,0,by have := v.le;omega,zero_le_one⟩
  else if h : 1 < x.1 then ⟨x.2,t+1,0,le_rfl,zero_le_one⟩
  else ⟨false,v.start,x.1,by have := v.le;omega,le_of_not_gt h⟩
theorem Meter.mono (v : Meter t) (x : ℝ × Bool) (h : v.kept = true) :
    (v.go x).kept = true := by simp [Meter.go,h]

def tally (A : Board n) (F : ℕ → Path n K) (i : Label n) (r t : ℕ) :=
  ∑ j ∈ Ico r t, dev A (F j) i

theorem tally_add (A : Board n) (F : ℕ → Path n K) (i : Label n) {r s t : ℕ}
    (h : r ≤ s) (g : s ≤ t) :
    tally A F i r t = tally A F i r s + tally A F i s t :=
  (sum_Ico_consecutive _ h g).symm
theorem tally_next (A : Board n) (F : ℕ → Path n K) (i : Label n) {r t : ℕ}
    (h : r≤t) : tally A F i r (t+1) = tally A F i r t + dev A (F t) i := by
  rw [tally_add A F i h (Nat.le_succ _)]
  simp [tally]

def excess (d D G s v : ℝ) (kept : Bool) :=
  if kept then max 0 (D+G-v-3) else max 0 D + 64*(G-s)^2 + d

def backup (d : ℝ) (A : Board n) (F : ℕ → Path n K) (i : Label n)
    (v : Meter t) (z : ℝ) :=
  excess d (tally A F i 0 v.start) (tally A F i v.start t) v.cur z v.kept

theorem backup_nn (hd : 0≤d) (A : Board n) (F : ℕ → Path n K) (i : Label n)
    (v : Meter t) (z : ℝ) : 0 ≤ backup d A F i v z := by
  unfold backup excess
  split <;> positivity

theorem backup_final (hd : 0 ≤ d) (A : Board n) (F : ℕ → Path n K) (i : Label n)
    (v : Meter t) {z : ℝ} (hz : z ≤ 1/8) :
    tally A F i 0 t ≤ backup d A F i v z + 4 := by
  unfold backup excess
  rw [tally_add A F i (Nat.zero_le _) v.le]
  split
  · exact le_trans (by linarith : _ ≤ tally A F i 0 v.start + tally A F i v.start t-z-3+4)
      (add_le_add (le_max_right _ _) le_rfl)
  have y := le_max_right (0:ℝ) (tally A F i 0 v.start)
  nlinarith [v.guard,sq_nonneg (tally A F i v.start t-v.cur-1),
    sq_nonneg (tally A F i v.start t-v.cur)]

theorem backup_kept (A : Board n) (F : ℕ → Path n K) (i : Label n)
    (v : Meter t) {z z' : ℝ} (y : v.kept=true) (h : dev A (F t) i ≤ z'-z)
    (x : ℝ × Bool) :
    backup d A F i (v.go x) z' ≤ backup d A F i v z := by
  simp only [backup,excess,Meter.go,y,if_true,tally_next A F i v.le]
  exact max_le_max le_rfl (by linarith)

theorem reset_error {D G s z : ℝ} (hd : 0 ≤ d) (hd1 : d≤1)
    (lo : 1<s) (hi : s≤2) (hz : 0≤z) (y : Bool) :
    excess d (D+G) 0 0 z y ≤ max 0 D + 64*(G-s)^2 +
      (if 3/4 < G then (if y then 0 else 4) else d) := by
  have le := le_max_right (0:ℝ) D
  have nn := le_max_left (0:ℝ) D
  have major : G ≤ 3 + 64*(G-s)^2 := by
    nlinarith [sq_nonneg (G-s-1),sq_nonneg (G-s)]
  cases y
  · simp only [excess,Bool.false_eq_true,if_false,zero_sub,neg_zero,zero_pow (by decide : 2≠0),
      mul_zero,add_zero]
    split
    · apply le_sub_iff_add_le.mp
      apply max_le <;> linarith [sq_nonneg (G-s)]
    rename_i sm
    have h : 3/4 ≥ G := le_of_not_gt sm
    have p : G ≤ 64*(G-s)^2 := by nlinarith [sq_nonneg (G-s+1/4)]
    apply add_le_add _ le_rfl
    apply max_le <;> linarith [sq_nonneg (G-s)]
  simp only [excess,if_true,add_zero]
  split <;> apply max_le <;> linarith [sq_nonneg (G-s)]

#print axioms backup_kept
#print axioms backup_final
#print axioms reset_error
end
end Review

