import J5Assemble
import J5Size
namespace J5Hard
open Matched J5Hull Finset Real
open scoped Classical
noncomputable section
variable {J : Type} [Fintype J] [Nonempty J] {k n N : ℕ}

open MeasureTheory
variable {s d Q : ℝ} {m h : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]

theorem room (rows : 4*(2:ℝ)^k*(width (Word h)+k) ≤ n)
    (cols : 2*(k:ℝ)*width (Word h) ≤ n) (small : 4*m ≤ n) :
    Fintype.card (R m k h × Bool) ≤ n ∧ Fintype.card (C k h × Bool) ≤ n := by
  rw [width,card] at rows cols
  simp only [R,C,Fintype.card_prod,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin,card]
  have a : 4*(2:ℕ)^k*(2^h+k) ≤ n := by exact_mod_cast rows
  have b : 2*k*2^h ≤ n := by exact_mod_cast cols
  constructor <;> nlinarith

theorem wide [NeZero n] (hs : 0 < s) (hs1 : s < 1)
    (large : 1000000 ≤ s*d) (u : s*d ≤ n*s)
    (v : s*d*s ≤ 1) (logb : (s*d)^2 ≤ log (2+n*s))
    (alg : Estimator n μ s Q) :
    (n:ℝ)*d/10^23 ≤ Q := by
  obtain ⟨k,hk,mink,maxk⟩ := groups large
  have p : 0 < √(k:ℝ) := by positivity
  have sq := Real.sq_sqrt (Nat.cast_nonneg k)
  have logx : 4*(k:ℝ) ≤ log (2+n*s) := by
    linarith only [pow_le_pow_left₀ (by positivity) maxk 2,logb,sq,Nat.cast_nonneg (α:=ℝ) k]
  obtain ⟨h,low,high⟩ := inflate hk hs (by nlinarith)
  have wh : s*width (Word h) ≤ 1 := by
    have t : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    have y : √(k:ℝ) ≤ (k:ℝ) := by nlinarith
    exact le_of_mul_le_mul_left (by linarith) (show 0 < (k:ℝ) by positivity)
  have rows := enough hs hs1 (large.trans u) logx wh
  have cols : 2*(k:ℝ)*width (Word h) ≤ n := by
    apply le_of_mul_le_mul_left _ hs
    linarith
  have lower : d ≤ 10^11*(k:ℝ)*width (Word h) := by
    apply le_of_mul_le_mul_left _ hs
    linarith
  let m := n / 4
  have n1 : 1000000 ≤ (n:ℝ) := large.trans (u.trans (mul_le_of_le_one_right
    (Nat.cast_nonneg n) hs1.le))
  have nm : 1000000 ≤ n := by exact_mod_cast n1
  have m1 : 0 < m := by unfold m;omega
  have m2 : 4*m ≤ n := by unfold m;omega
  have m3 : (n:ℝ) ≤ 8*m := by exact_mod_cast (show n ≤ 8*m by unfold m;omega)
  let : NeZero k := ⟨hk.ne'⟩
  let : NeZero m := ⟨m1.ne'⟩
  obtain ⟨r,d'⟩ := room rows cols m2
  obtain ⟨R⟩ := fit r
  obtain ⟨C⟩ := fit d'
  have b := (construct R C hs low).lower hs alg
  have w : 0 < width (Word h) := width_pos
  linarith only [b,mul_le_mul_of_nonneg_left lower (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_right m3 (show 0 ≤ (k:ℝ)*width (Word h) by positivity),
    show 0 ≤ (m:ℝ)*k*width (Word h) by positivity]

#print axioms wide
end
end J5Hard