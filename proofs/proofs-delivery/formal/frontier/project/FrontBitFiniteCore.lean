import FrontBitSpec
import FrontBitTransfer

/-! A finite binary hard family bounds the expected budget at a single
dimension. One threshold works for all three tasks and private laws. -/
namespace Paper01.FrontBitFinite
open Filter MeasureTheory BinaryReduction.WholeWindow PathCollision ValueQueryModel

private theorem clean {q Z : ℝ} (big : 24 ≤ Z)
    (hit : (1/12 : ℝ) ≤ (⌈12*q⌉₊ : ℝ) * (1/Z)) : Z/288 ≤ q := by
  have pos : 0<Z := by linarith
  rw [← div_eq_mul_one_div] at hit
  have lower := (le_div_iff₀ pos).mp hit
  have hq : 0 ≤ 12*q := by
    by_contra! hn
    rw [Nat.ceil_eq_zero.mpr hn.le, Nat.cast_zero] at lower
    linarith
  linarith [Nat.ceil_lt_add_one hq]

theorem from_hard (h L : ℕ) (hh : 0<h) (hL : 0<L) (s : ℝ)
    (hs : s<1/(2*(h:ℝ)*((h:ℝ)*L+1))) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ (hm : 2≤m) (R : ℕ) (t : Task) (q : ℝ)
      {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
      let n := FrontBitSpec.size h L m
      letI : NeZero n := ⟨(FrontBitSpec.size_pos hh (by omega : 0<m)).ne'⟩
      FrontBitSpec.Hard h L m R s hh (by omega) →
      HasAlgorithm (n:=n) μ .binary t s R q → (m:ℝ)^L*m/288 ≤ q := by
  obtain ⟨M,hM⟩ := eventually_atTop.1
    (FrontBudget.eventual_mass L (by omega) (FrontSearchCore.mass h L s) (1/2)
      (FrontSearchCore.mass_pos h L hh s hs) (by norm_num))
  refine ⟨max 24 M,?_⟩
  intro m hm hm2 R t q Ω _ μ _
  let n := FrontBitSpec.size h L m
  let : NeZero n := ⟨(FrontBitSpec.size_pos hh (by omega : 0<m)).ne'⟩
  change FrontBitSpec.Hard h L m R s hh (by omega) → HasAlgorithm (n:=n) μ .binary t s R q → _
  intro worlds run
  obtain ⟨W,fw,nw,A,bounded,separation,coupled,hard⟩ := worlds
  let := fw
  let := nw
  have h24 : (24:ℝ) ≤ m := by exact_mod_cast (le_trans (le_max_left ..) hm)
  have pow1 : (1:ℝ) ≤ (m:ℝ)^L := one_le_pow₀ (by linarith) (n:=L)
  apply clean (Z:=(m:ℝ)^L*m) (by nlinarith only [h24, mul_le_mul_of_nonneg_right pow1 (Nat.cast_nonneg (α:=ℝ) m)])
  by_cases isGap : t=.gap
  · subst t
    have needed := FrontBitTransfer.required_search (n:=n) (A true) R s _ _ (bounded true) hard μ q run
    have small := hM m ((le_max_right ..).trans hm)
    linarith only [needed,small]
  · have bearing : t=.value ∨ t=.both := by cases t <;> simp_all
    have sep (w : W) : s < FrontTransfer.val (A true w) - FrontTransfer.val (A false w) := by
      linarith only [hs,separation w]
    exact FrontBitTransfer.required (n:=n) A R s _ bounded sep coupled μ t bearing q run

#print axioms from_hard
end Paper01.FrontBitFinite
