import Q5Queue

namespace Review
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M r t k K T : ℕ} {X Y I : Type} {q e q' e' c : ℝ}

open Review.Engine
variable {b L P d : ℝ}

variable {D ℓ l j a : ℕ} {f w z x y H : ℝ} 
namespace Timed

variable {A : Board n} {F : ℕ → Path n K} {i : Label n}

def shortCost (s : Tuning T) (D : ℕ) (f w : ℝ) :=
  1024*s.c*D^2*f + w*(2*D*shrink f)

def stayWait (u : Pause t a) (ok : Bool) : Slot (t+1) (a+1) :=
  if ok then .ready ⟨true,u.r,0,Nat.le_succ_of_le (u.born.le.trans u.made),zero_le_one⟩
  else .wait ⟨u.r,u.j,u.x,u.born,Nat.le_succ_of_le u.made,u.lo,u.hi,by have := u.delay;omega⟩

theorem stay_start (u : Pause t a) (ok : Bool) : (stayWait u ok).base.start=u.r := by
  cases ok <;> rfl
theorem stay_keep (u : Pause t a) (ok : Bool) : (stayWait u ok).base.kept=ok := by
  cases ok <;> rfl

theorem duration (u : Pause t a) (le : a<D) : t+1-u.j ≤ D := by
  have := u.delay;omega

theorem short_risk (s : Tuning T) (hJ : 0<J) (hK : 0<K) (A : Grid n J)
    (F : ℕ → Path n K) (i : Label n) (u : Pause t a) (ok : Bool)
    (hz : 0≤z) (ww : 0≤w) (le : a<D) :
    let G := tally (board A) F i u.j (t+1)
    w*Slot.risk s.d (board A) F i (stayWait u ok) z ≤
      w*Slot.risk s.d (board A) F i (.wait u) x +
        if ok then 0 else feeCost D G w * mark (3/4<G) := by
  intro G
  have step (j) := dev_le hJ hK A (F j) i
  cases ok
  · have val : G ≤ D := by
      have y := sum_le_sum (s:=Ico u.j (t+1)) (fun j _ => step j)
      simp only [sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one] at y
      exact y.trans (Nat.cast_le.mpr (duration u le))
    have high : w*max 0 (G-3/4) ≤ feeCost D G w * mark (3/4<G) := by
      by_cases g : 3/4<G
      · rw [feeCost,if_pos g,mark,if_pos g,mul_one,mul_comm (D:ℝ)]
        exact mul_le_mul_of_nonneg_left (max_le (by positivity) (by linarith)) ww
      rw [max_eq_left (by linarith : G-3/4≤0),feeCost,if_neg g,zero_mul,mul_zero]
    simp only [stayWait,Bool.false_eq_true,if_false,Slot.risk,waitRisk]
    unfold G at high ⊢
    linarith only [high,mul_nonneg ww (le_max_left (0:ℝ) (tally (board A) F i u.j t-3/4))]
  have y := clearance (C:=tally (board A) F i 0 u.r) (G:=tally (board A) F i u.r u.j)
    (W:=tally (board A) F i u.j t) u.hi hz (step t)
  simp only [stayWait,if_true,Slot.risk,waitRisk,add_zero]
  apply mul_le_mul_of_nonneg_left _ ww
  rw [tally_add (board A) F i (Nat.zero_le u.j) (Nat.le_succ_of_le u.made),
    tally_add (board A) F i (Nat.zero_le u.r) u.born.le,tally_next _ _ _ u.made]
  linarith [s.dp]

theorem short_tax (s : Tuning T) (A : Board n) (F : ℕ → Path n K) (i : Label n)
    (u : Pause t a) (ok : Bool) :
    let G := tally A F i u.j (t+1)
    s.tax (stayWait u ok).base (i∈hot (t+1) A F) ≤
      s.tax u.base (i∈hot t A F) + s.low + if ok then s.P*mark (G≤1/4) else 0 := by
  intro G
  have hit : 1/4<G → i ∈ hot (t+1) A F := fun g =>
    mem_filter.mpr ⟨mem_univ _,u.j,t+1,Nat.le_succ_of_le u.made,le_rfl,g⟩
  have e : s.P*mark (ok=true ∧ i ∉ hot (t+1) A F) ≤
      (if ok then s.P*mark (G≤1/4) else 0) := by
    split
    · exact mul_le_mul_of_nonneg_left (mark_mono (fun h => le_of_not_gt (fun y => h.2 (hit y))))
        s.pp.le
    rename_i ne
    simp [ne,mark]
  have ht := mul_le_mul_of_nonneg_left (mark_mono (hot_inc (t:=t) A F i))
    (mul_nonneg s.hi (Nat.cast_nonneg u.r))
  rw [Tuning.tax,stay_start,stay_keep,Tuning.tax,Nat.cast_succ]
  change _ ≤ s.P*mark (false=true ∧ i ∉ hot t A F) + s.low*((t:ℝ)-u.r) -
    s.high*u.r*mark (i∈hot t A F) + _ + _
  linarith only [e,ht,mul_nonneg s.pp.le (mark_nn (false=true ∧ i ∉ hot t A F))]

theorem reserve_return (s : Tuning T) (A : Board n) (F : ℕ → Path n K) (i : Label n)
    (u : Pause t a) (le : a<D) (fp : 0≤f) :
    let G := tally A F i u.j (t+1)
    batchLoss s.c (t+1-u.j)*(if G≤1/4 then f else 3*s.L-f) +
      reserve s D*t*mark (i∈hot t A F) ≤
      1024*s.c*D^2*f + reserve s D*(t+1:ℕ)*mark (i∈hot (t+1) A F) := by
  intro G
  have old := mul_le_mul_of_nonneg_left (mark_mono (hot_inc (t:=t) A F i))
    (mul_nonneg (reserve_nn s (D:=D)) (Nat.cast_nonneg t))
  have gained := mul_nonneg (reserve_nn s (D:=D)) (mark_nn (i∈hot (t+1) A F))
  have size : batchLoss s.c (t+1-u.j) ≤ 1024*s.c*D^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (duration u le)) _) (mul_nonneg (by norm_num) s.cp.le)
  rw [Nat.cast_succ]
  split
  · linarith only [gained,old,mul_le_mul_of_nonneg_right size fp]
  rename_i lg
  have hit : i ∈ hot (t+1) A F := mem_filter.mpr
    ⟨mem_univ _,u.j,t+1,Nat.le_succ_of_le u.made,le_rfl,lt_of_not_ge lg⟩
  have up : batchLoss s.c (t+1-u.j)*(3*s.L-f) ≤ reserve s D := by
    unfold reserve
    linarith only [mul_le_mul_of_nonneg_right size s.lp.le,
      mul_nonneg (batch_nn s.cp.le (t+1-u.j)) fp]
  have one : mark (i ∈ hot (t+1) A F)=1 := by simp [mark,hit]
  rw [one] at old ⊢
  linarith only [old,up,mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤1024)
    s.cp.le) (sq_nonneg (D:ℝ))) fp]

#print axioms short_risk
#print axioms reserve_return
end Timed
end
end Review

