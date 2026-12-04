import FrontBitWitness
import FrontBitTransfer
import FrontPadNative

/-! Effective lower bounds on padded binary games at a nonconstant precision.
The possible private random laws and admissible algorithms are exactly those
of the original paper. The cost threshold has no hidden size dependence. -/
namespace Paper01.DiagFront
open MeasureTheory BinaryReduction.WholeWindow

private theorem clean_cost {q Z : ℝ} (big : 24 ≤ Z)
    (hit : (1/12 : ℝ) ≤ (⌈12*q⌉₊ : ℝ) * (1/Z)) : Z/288 ≤ q := by
  have pos : 0<Z := by linarith
  rw [← div_eq_mul_one_div] at hit
  have lower := (le_div_iff₀ pos).mp hit
  have hq : 0 ≤ 12*q := by
    by_contra! hn
    rw [Nat.ceil_eq_zero.mpr hn.le, Nat.cast_zero] at lower
    linarith
  linarith [Nat.ceil_lt_add_one hq]

/-- A completely explicit bound for value estimation. Parameters and precision
may all depend on the ambient dimension. -/
theorem binary_block (n h L m R : ℕ) [NeZero n]
    (hh : 0<h) (hL : 0<L) (hm : 24 ≤ m) (hr : R ≤ h*L)
    (fit : ((h*L+1)*m^L)*(2*h) ≤ n)
    (s : ℝ) (hs : s < 1/(2*(h:ℝ)*((h:ℝ)*L+1)))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (q : ℝ) (run : HasAlgorithm (n:=n) μ .binary .value s R q) :
    (m:ℝ)^L*m/288 ≤ q := by
  let b := FrontBitSpec.size h L m
  let : NeZero b := ⟨(FrontBitSpec.size_pos hh (by omega : 0 < m)).ne'⟩
  have small := FrontPadNative.restrict (n:=b) fit run
  obtain ⟨W,fw,nw,A,bounded,separation,coupled,_⟩ :=
    FrontBitWitness.hard h L m R hh hL (by omega) hr s hs
  let := fw
  let := nw
  have sep (w : W) : s < FrontTransfer.val (A true w) - FrontTransfer.val (A false w) := by
    linarith only [hs, separation w]
  apply clean_cost (Z:=(m:ℝ)^L*m)
  · have hreal : (24:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
    have hp : 1 ≤ (m:ℝ)^L := one_le_pow₀ (by linarith) (n:=L)
    nlinarith only [hreal,mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α:=ℝ) m)]
  · exact FrontBitTransfer.required (n:=b) A R s _ bounded sep coupled μ .value (Or.inl rfl) q small

#print axioms binary_block
end Paper01.DiagFront
