import Q5Meter
import Q5Review

namespace Review
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M r t k K T : ℕ} {X Y I : Type} {q e q' e' c : ℝ}

open Review.Engine
variable {b L P d : ℝ}

structure Tuning (T : ℕ) where
  c : ℝ
  P : ℝ
  L : ℝ
  b : ℝ
  d : ℝ
  m : ℕ
  cp : 0<c
  pp : 0<P
  bp : 1≤b
  cap : b≤L
  dp : 0<d
  du : d≤1
  rare : 8*shrink b ≤ d
  mp : 0<m

namespace Tuning
variable (s : Tuning T)

def low := 1024*s.c*T*s.b
def high := 3072*s.c*T*s.L
theorem bl : 0 < s.b := by linarith [s.bp]
theorem lp : 0 < s.L := s.bl.trans_le s.cap
theorem lo : 0 ≤ s.low := by have := s.cp;have := s.bl;unfold low;positivity
theorem hi : 0 ≤ s.high := by have := s.cp;have := s.lp;unfold high;positivity

def tax (v : Meter t) (h : Prop) :=
  s.P*mark (v.kept=true ∧ ¬h) + s.low*((t:ℝ)-v.start) - s.high*v.start*mark h

theorem floor (v : Meter t) (h : Prop) (ht : t ≤ T) :
    s.P*mark (v.kept=true ∧ ¬h) - s.high*T*mark h ≤ s.tax v h := by
  have age : (v.start:ℝ) ≤ t := Nat.cast_le.mpr v.le
  have old : (v.start:ℝ) ≤ T := Nat.cast_le.mpr (v.le.trans ht)
  unfold tax
  linarith only [mul_nonneg s.lo (sub_nonneg.mpr age),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left old s.hi) (mark_nn h)]

theorem roll (v : Meter t) (v' : Meter (t+1))
    (r : v'.start=v.start) (y : v'.kept=v.kept)
    {h h' : Prop} (hh : h → h') : s.tax v' h' ≤ s.tax v h + s.low := by
  have mono := mark_mono hh
  have adm : mark (v'.kept=true ∧ ¬h') ≤ mark (v.kept=true ∧ ¬h) := by
    rw [y]
    exact mark_mono (fun e => ⟨e.1,fun z => e.2 (hh z)⟩)
  unfold tax
  rw [r,Nat.cast_succ]
  linarith only [mul_le_mul_of_nonneg_left adm s.pp.le,
    mul_le_mul_of_nonneg_left mono (mul_nonneg s.hi (Nat.cast_nonneg v.start))]

theorem tax_reset (ht : t<T) (v : Meter t) (v' : Meter (t+1))
    (r : v'.start=t+1) {h h' : Prop} (hh : h → h') (G : ℝ)
    (large : 1/4<G → h') :
    s.tax v' h' + batchLoss s.c (t+1-v.start)*(if G≤1/4 then s.b else 3*s.L-s.b)
      ≤ s.tax v h + s.low + (if v'.kept then s.P*mark (G≤1/4) else 0) := by
  have adm : s.P*mark (v'.kept=true ∧ ¬h') ≤
      (if v'.kept then s.P*mark (G≤1/4) else 0) := by
    split
    · exact mul_le_mul_of_nonneg_left (mark_mono (fun y => le_of_not_gt (fun g => y.2 (large g))))
        s.pp.le
    rename_i ne
    simp [ne,mark]
  have old := mul_nonneg s.pp.le (mark_nn (v.kept=true ∧ ¬h))
  let a := (t:ℝ)+1-v.start
  have vs := v.le
  have p : 0 ≤ a := by unfold a;exact sub_nonneg.mpr (by exact_mod_cast Nat.le_succ_of_le vs)
  have u : a ≤ T := by
    have y : (t:ℝ)+1 ≤ T := by exact_mod_cast ht
    unfold a
    linarith [show 0 ≤ (v.start:ℝ) by positivity]
  have w : a^2 ≤ T*a := by nlinarith
  have eq : ((t+1-v.start:ℕ):ℝ) = a := by unfold a;rw [Nat.cast_sub (by omega),Nat.cast_succ]
  unfold tax batchLoss
  rw [r,eq,Nat.cast_succ]
  have hot : s.high*v.start*mark h ≤ s.high*v.start*mark h' :=
    mul_le_mul_of_nonneg_left (mark_mono hh) (mul_nonneg s.hi (Nat.cast_nonneg _))
  have lo := mul_nonneg s.lo p
  have hi := mul_nonneg (mul_nonneg s.hi p) (mark_nn h')
  have cost : 1024*s.c*a^2*(if G≤1/4 then s.b else 3*s.L-s.b) ≤
      s.low*a + s.high*a*mark h' := by
    split
    · apply le_add_of_le_of_nonneg _ hi
      unfold low
      linarith only [mul_le_mul_of_nonneg_left w (mul_pos s.cp s.bl).le]
    rename_i ne
    have mh : mark h' = 1 := by simp [mark,large (lt_of_not_ge ne)]
    rw [mh,mul_one]
    apply le_add_of_nonneg_of_le lo
    unfold high
    linarith only [mul_le_mul_of_nonneg_left w (mul_pos s.cp s.lp).le,
      mul_nonneg (mul_pos s.cp s.bl).le (sq_nonneg a)]
  unfold a at cost ⊢
  linarith only [cost,hot,adm,old]

#print axioms tax_reset
end Tuning
end
end Review

