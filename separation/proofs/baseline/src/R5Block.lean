import FrontBitRates
import FirstReadNormalForm

namespace RoundBudget
open Real MeasureTheory Paper01 Paper01.FirstReadNormalForm BinaryReduction.WholeWindow
open scoped Classical
noncomputable section
variable {n R h L m : ℕ} {s p q a : ℝ} {D : InputClass} {task : Task}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def volume (h L : ℕ) : ℝ := 2*(h:ℝ)*((h:ℝ)*L+1)

theorem enough_mass (hh : 0<h) (hL : 0<L)
    (hs : 2*s*volume h L ≤ 1)
    (hm : 600*volume h L ≤ m) :
    2 ≤ (m:ℝ)^L * FrontSearchCore.mass h L s := by
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  let k := (h:ℝ)*L+1
  have k1 : 1 ≤ k := by unfold k;linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) h) (Nat.cast_nonneg (α:=ℝ) L)]
  have k2 : 2*k ≤ volume h L := by
    change _ ≤ 2*(h:ℝ)*k
    nlinarith [mul_le_mul_of_nonneg_right hh' (by linarith : 0 ≤ k)]
  have mm : 1 ≤ (m:ℝ) := by linarith
  have mk : 4*k ≤ (m:ℝ)^L := by
    have e := pow_le_pow_right₀ mm (show 1 ≤ L from hL)
    rw [pow_one] at e;linarith
  have mass : 1 ≤ (2*k) * FrontSearchCore.mass h L s := by
    change 2*s*(2*(h:ℝ)*k) ≤ 1 at hs
    change 1 ≤ (2*k)*(1/k-2*h*s)
    have t : k*(1/k) = 1 := by rw [one_div,mul_inv_cancel₀ (by linarith : k ≠ 0)]
    linarith only [t,hs]
  have hp : 0 ≤ FrontSearchCore.mass h L s := by
    by_contra! bad
    linarith [mul_neg_of_pos_of_neg (by linarith : 0<2*k) bad]
  linarith only [mass,mul_le_mul_of_nonneg_right mk hp]

theorem bit_block [NeZero n] (hh : 0<h) (hL : 0<L)
    (hs : 2*s*volume h L ≤ 1) (hm : 2 ≤ m) (hmod : 600*volume h L ≤ m)
    (fit : volume h L * (m:ℝ)^L ≤ n)
    (big : 288*(n*q) < (m:ℝ)^L*m)
    (alg : FirstReadAlgorithm (n:=n) μ D task s R (n*q)) :
    h*L < R := by
  by_contra! hr
  have ht : s < 1/(2*(h:ℝ)*((h:ℝ)*L+1)) := by
    apply (lt_div_iff₀ (by positivity)).mpr
    unfold volume at hs
    linarith
  let b := FrontBitSpec.size h L m
  have hb : 0<b := FrontBitSpec.size_pos hh (by omega)
  let : NeZero b := ⟨hb.ne'⟩
  have within : b ≤ n := by
    have ee : (b:ℝ) = volume h L*(m:ℝ)^L := by unfold b FrontBitSpec.size volume;push_cast;ring
    exact_mod_cast (ee.le.trans fit)
  have orig : HasAlgorithm (n:=n) μ .binary task s R (n*q) := by
    obtain ⟨ask,out,ok⟩ := firstRead_to_original μ alg
    exact ⟨ask,out,fun A ha => ok A (binary_allowed D ha)⟩
  have run := FrontPadNative.restrict within orig
  obtain ⟨W,fw,nw,A,bounded,separation,coupled,hard⟩ :=
    FrontBitWitness.hard h L m R hh hL hm hr s ht
  let := fw
  let := nw
  have hi : (1/12:ℝ) ≤ (⌈12*(n*q)⌉₊:ℝ)*(1/((m:ℝ)^L*m)) := by
    by_cases isGap : task=.gap
    · subst task
      have needed := FrontBitTransfer.required_search (n:=b) (A true) R s _ _ (bounded true)
        hard μ (n*q) run
      have small : 1/((m:ℝ)^L*FrontSearchCore.mass h L s) ≤ 1/2 :=
        one_div_le_one_div_of_le (by norm_num) (enough_mass hh hL hs hmod)
      linarith only [needed,small]
    have bearing : task=.value ∨ task=.both := by cases task <;> simp_all
    have sep (w : W) : s < FrontTransfer.val (A true w) - FrontTransfer.val (A false w) := by
      linarith only [ht,separation w]
    exact FrontBitTransfer.required (n:=b) A R s _ bounded sep coupled μ task bearing (n*q) run
  have h24 : 24 ≤ (m:ℝ) := by
    have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
    unfold volume at hmod
    linarith [mul_nonneg (sq_nonneg (h:ℝ)) (Nat.cast_nonneg (α:=ℝ) L)]
  have pow1 := one_le_pow₀ (by linarith : 1 ≤ (m:ℝ)) (n:=L)
  have hZ : 24 ≤ (m:ℝ)^L*m := by linarith [mul_le_mul_of_nonneg_right pow1 (Nat.cast_nonneg (α:=ℝ) m)]
  rw [← div_eq_mul_one_div] at hi
  have lower := (le_div_iff₀ (by linarith : 0<(m:ℝ)^L*m)).mp hi
  have hq : 0 ≤ 12*(n*q) := by
    by_contra! hn
    rw [Nat.ceil_eq_zero.mpr hn.le,Nat.cast_zero] at lower
    linarith only [lower,hZ]
  linarith only [lower,hZ,big,Nat.ceil_lt_add_one hq]

#print axioms enough_mass
#print axioms bit_block
end
end RoundBudget

