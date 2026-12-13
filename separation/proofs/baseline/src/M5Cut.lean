import M5Energy
import Q5Channel

namespace Review.Scan
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch Engine
open scoped Classical
noncomputable section
variable {n J m K N T t : ℕ} {s e q W H : ℝ}


def samples (W : ℝ) (T : ℕ) := ⌈256*T*log W⌉₊

theorem thermal (hw : 1 < W) (ht : 0<T) (u : t≤T) :
    0 < samples W T ∧ exp (t*drift (tilt W) (samples W T)) ≤ W := by
  have lp := Real.log_pos hw
  have bw : 256*T*log W ≤ (samples W T:ℝ) := Nat.le_ceil _
  have sp : 0 < (samples W T:ℝ) := lt_of_lt_of_le (by positivity) bw
  refine ⟨Nat.cast_pos.mp sp,?_⟩
  rw [← Real.le_log_iff_exp_le (by linarith)]
  unfold tilt drift
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  have uv : (t:ℝ)≤T := Nat.cast_le.mpr u
  linarith only [mul_le_mul_of_nonneg_right bw lp.le,
    mul_le_mul_of_nonneg_right uv (sq_nonneg (log W)),mul_nonneg (Nat.cast_nonneg (α:=ℝ) T)
      (sq_nonneg (log W))]

def admitSet (D : Team n) (x : Vector n) := D.filter fun i => 1<(x i).r

theorem safeguards [NeZero n] (hw : 1 < W) (hh : 0 < H) (hu : H ≤ W^8)
    (ht : 0<T) (u : t≤T) {D : Team n} {x : Vector n}
    (cheap : energy W H (samples W T) t D x < 1)
    (few : ((D.filter fun i => 1/4 < (x i).b).card:ℝ) ≤ H) :
    ((admitSet D x).card:ℝ) ≤ H+n/W^2 ∧
    ∀ i ∈ D, (x i).r ≤ 1 → (x i).z ≤ 4 := by
  have wp : 0 < W := by linarith
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have tau := (thermal hw ht u).2
  obtain ⟨a,b⟩ := nn (tilt W) D x
  have ub (c : ℝ) (hc : 0<c) : bank W c (samples W T) t ≤ c*W^5 := by
    unfold bank
    linarith only [mul_le_mul_of_nonneg_right tau (by positivity : 0 ≤ c*W^4)]
  have hi : aSum (tilt W) D x < n*W^5 :=
    ((div_lt_one (by unfold bank;positivity)).mp
      (lt_of_le_of_lt (le_add_of_nonneg_right (div_nonneg b (by unfold bank;positivity))) cheap)).trans_le (ub _ np)
  have lo : bSum (tilt W) D x < W^13 := by
    apply lt_of_lt_of_le _ (show H*W^5 ≤ W^13 by
      linarith only [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ W^5)])
    exact ((div_lt_one (by unfold bank;positivity)).mp
      (lt_of_le_of_lt (le_add_of_nonneg_left (div_nonneg a (by unfold bank;positivity))) cheap)).trans_le (ub _ hh)
  have lp := Real.log_pos hw
  constructor
  · let B := D.filter fun i => 1/4 < (x i).b
    let C := admitSet D x \ B
    have inc : C ⊆ D := fun i h => (mem_filter.mp (mem_sdiff.mp h).1).1
    have l (i) (h : i ∈ C) : W^7 ≤ upper (tilt W) (x i) := by
      obtain ⟨mem,ne⟩ := mem_sdiff.mp h
      obtain ⟨di,r⟩ := mem_filter.mp mem
      have v : (x i).b ≤ 1/4 := le_of_not_gt fun k => ne (mem_filter.mpr ⟨di,k⟩)
      unfold upper tilt
      rw [←Real.log_le_log_iff (by positivity) (exp_pos _),log_pow,log_exp]
      push_cast
      nlinarith only [mul_le_mul_of_nonneg_left v lp.le,mul_le_mul_of_nonneg_left r.le lp.le,lp]
    have y := (sum_le_sum l).trans (sum_le_sum_of_subset_of_nonneg inc
      (fun i _ _ => show 0 ≤ upper (tilt W) (x i) from (exp_pos _).le))
    rw [sum_const,nsmul_eq_mul] at y
    have small : (C.card:ℝ) ≤ n/W^2 := by
      rw [le_div_iff₀ (by positivity)]
      apply le_of_mul_le_mul_right _ (by positivity : 0 < W^5)
      linarith only [y.trans hi.le]
    have inc2 : admitSet D x ⊆ B ∪ C := by
      intro i h
      by_cases g : i∈B
      · exact mem_union_left _ g
      · exact mem_union_right _ (mem_sdiff.mpr ⟨h,g⟩)
    have e := (card_le_card inc2).trans (card_union_le ..)
    exact (Nat.cast_le.mpr e).trans (by rw [Nat.cast_add];exact add_le_add few small)
  · intro i hi hr
    by_contra! z
    have l : W^13 ≤ lower (tilt W) (x i) := by
      rw [lower,if_neg (not_or.mpr ⟨by linarith,hr.not_gt⟩),←Real.log_le_log_iff
        (by positivity) (exp_pos _),log_pow,log_exp]
      unfold tilt;push_cast
      nlinarith only [mul_le_mul_of_nonneg_left z.le lp.le,mul_le_mul_of_nonneg_left hr lp.le,lp]
    apply lo.not_ge
    exact l.trans (single_le_sum (f:=fun i => lower (tilt W) (x i))
      (fun j _ => by unfold lower;split <;> positivity) hi)

#print axioms safeguards
#print axioms thermal
end
end Review.Scan
