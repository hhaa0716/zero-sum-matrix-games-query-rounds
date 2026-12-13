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

variable (s : Tuning T)

def resolved (t : ℕ) (ok : Bool) : Meter t := ⟨ok,t,0,le_rfl,zero_le_one⟩

theorem discharge {G : ℝ} (u : Pause t a) (ht : t≤T) (ok : Bool) (h : Prop)
    (big : 1/4<G → h) :
    s.tax (resolved t ok) h + batchLoss s.c (u.j-u.r)*(if G≤1/4 then s.b else 3*s.L-s.b) ≤
      s.tax u.base h + (if ok then s.P*mark (G≤1/4) else 0) := by
  cases t with
  | zero => have := u.born;have := u.made;omega
  | succ t =>
    have hr : u.r≤t := by have := u.born;have := u.made;omega
    let v : Meter t := ⟨false,u.r,0,hr,zero_le_one⟩
    have tax := s.tax_reset ht v (resolved (t+1) ok) rfl (h:=h) id G big
    have eq : s.tax u.base h = s.tax v h + s.low := by
      simp only [Tuning.tax,Pause.base,v,Nat.cast_succ]
      ring
    rw [eq]
    change _ ≤ s.tax v h+s.low+(if (resolved (t+1) ok).kept then s.P*mark (G≤1/4) else 0)
    apply le_trans _ tax
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_right
    · unfold batchLoss
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) s.cp.le)
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.sub_le_sub_right u.made _)) _
    split <;> linarith [s.cap,s.bl]

theorem charge_long (ht : t≤T) (A : Board n) (F : ℕ → Path n K) (i : Label n)
    (u : Pause t a) (ok : Bool) (hz : 0≤z) (ww : 0≤w)
    (rare : 12*shrink s.b ≤ s.d) (D : ℕ) :
    let G := tally A F i u.r u.j
    billed s D A F i (.ready (resolved t ok) : Slot t ℓ) w z -
      (billed s D A F i (.wait u) w z + s.P*shrink s.L) ≤
    fee G s.P (feeCost 6 G w) ok -
      allowance G s.P (feeCost 6 G w) (batchLoss s.c (u.j-u.r)) s.b s.L := by
  intro G
  let C := tally A F i 0 u.r
  let W := tally A F i u.j t
  have large : 1/4<G → i∈hot t A F := fun g =>
    mem_filter.mpr ⟨mem_univ _,u.r,u.j,u.born.le,u.made,g⟩
  have tax := discharge s u ht ok _ large
  have risk := long_risk (C:=C) (G:=G) (W:=W) u.lo u.hi hz ww s.dp.le s.du rare ok
  have eq : tally A F i 0 t = C+G+W := by
    rw [tally_add A F i (Nat.zero_le _) u.made,tally_add A F i (Nat.zero_le _) u.born.le]
  have e : Slot.risk s.d A F i (.ready (resolved t ok) : Slot t ℓ) z =
      (if ok then finalRisk (C+G+W) z else max 0 (C+G+W)+s.d) := by
    rw [Slot.risk,eq]
    cases ok
    · have ze : tally A F i t t = 0 := by simp [tally]
      simp only [resolved,backup,excess,Bool.false_eq_true,if_false,eq,ze]
      ring
    rfl
  rw [billed,billed,e,Slot.base,Slot.base,Slot.risk,allowance,fee]
  unfold G C W at risk ⊢
  unfold G at tax
  cases ok <;> simp only [Bool.false_eq_true,if_false,if_true] at tax risk ⊢ <;>
    linarith only [tax,risk]

#print axioms charge_long
end Timed
end
end Review

