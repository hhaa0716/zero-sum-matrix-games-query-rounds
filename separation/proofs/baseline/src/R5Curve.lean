import R5Scale
import R5Zero
import R5Log

namespace RoundBudget
open Real MeasureTheory Paper01 Paper01.FirstReadNormalForm BinaryReduction.WholeWindow
open scoped Classical
noncomputable section
variable {n R h L m : ℕ} {s p q a : ℝ} {D : InputClass} {task : Task}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def exponentCost (n : ℕ) (s q : ℝ) := √(s*max s (log q/log n))

theorem uniform_curve [NeZero n]
    (hn : 1200 ≤ log (n:ℝ)) (hn6 : 6 < (n:ℝ))
    (hs : 2*log (log n)/log n ≤ s) (hs2 : s<1/2)
    (hq : 1 ≤ q) (hq1 : q ≤ (n:ℝ)*s^2/1000)
    (alg : FirstReadAlgorithm (n:=n) μ D task s R (n*q)) :
    1 ≤ 96*(R:ℝ)*exponentCost n s q := by
  let t := max s (log q/log n)
  have ts : s ≤ t := le_max_left ..
  have sp := (base_conditions hn hs).1
  have tp : 0<t := sp.trans_le ts
  have rad : 0 < √(s*t) := by positivity
  change _ ≤ 96*(R:ℝ)*√(s*t)
  by_cases mid : t ≤ 1/32
  · have eq : max (4*t) (2*s) = 4*t := max_eq_left (by linarith)
    obtain ⟨h,L,hh,hL,he,hf,hr⟩ := FrontGeneral.rounded (4*t) (2*s) (by positivity)
      (by rw [eq];linarith)
    have hf' : 2*s*volume h L ≤ 1 := ((lt_div_iff₀ (by positivity)).mp hf).le
    have z := blocked hh (by omega : 0<L) hf' hq (small_scale hn hs hq hh (by omega) hf' he) alg
    have z' : (h:ℝ)*L < R := by exact_mod_cast z
    rw [eq] at hr
    have e := (div_le_iff₀ (by positivity)).mp (hr.trans z'.le)
    have b : √(2*s*(4*t)) ≤ 8*√(s*t) := by
      apply Real.sqrt_le_iff.mpr
      rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ s*t)]
      constructor
      · positivity
      · linarith [mul_pos sp tp]
    linarith only [e,mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) R)]
  by_cases sm : s ≤ 1/16
  · obtain ⟨h,hh,hf,hr⟩ := FrontSingleLayer.parameters (by positivity : 0<2*s) (by linarith)
    have hf' : 2*s*volume h 1 ≤ 1 := by
      unfold volume
      simpa using ((lt_div_iff₀ (by positivity)).mp hf).le
    have z := blocked hh (by decide : 0<1) hf' hq (big_scale hq1 hh hf' sp) alg
    have z' : (h:ℝ) < R := by exact_mod_cast (by simpa using z : h < R)
    have e := (div_le_iff₀ (by positivity)).mp (hr.trans z'.le)
    have b : √(2*s) ≤ 12*√(s*t) := by
      apply Real.sqrt_le_iff.mpr
      rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ s*t)]
      constructor
      · positivity
      · linarith [mul_le_mul_of_nonneg_left (le_of_not_ge mid) sp.le]
    linarith only [e,mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) R)]
  have hr : (1:ℝ) ≤ R := by exact_mod_cast positive hn6 hs2 alg
  have b : s ≤ √(s*t) := by
    apply (Real.le_sqrt sp.le (by positivity)).mpr
    rw [sq]
    exact mul_le_mul_of_nonneg_left ts sp.le
  linarith [mul_le_mul_of_nonneg_right hr rad.le]

theorem shallow_curve [NeZero n]
    (hn : 1200 ≤ log (n:ℝ)) (hn6 : 6 < (n:ℝ))
    (hs : 2*log (log n)/log n ≤ s) (hs2 : s<1/2)
    (hq : 1 ≤ q) (hq1 : q ≤ (n:ℝ)*s^2/1000)
    (shallow : log (log n) ≤ q)
    (alg : FirstReadAlgorithm (n:=n) μ D task s R (n*q)) :
    (depth n q:ℝ) ≤ 288*(R:ℝ)*exponentCost n s q := by
  have h := uniform_curve hn hn6 hs hs2 hq hq1 alg
  have d : depth n q ≤ 3 := by
    unfold depth
    rw [star_log (by linarith : 1<(n:ℝ)),star_log (by linarith : 1<log (n:ℝ))]
    have := star_mono shallow
    omega
  linarith only [h,show (depth n q:ℝ) ≤ 3 by exact_mod_cast d]

#print axioms uniform_curve
#print axioms shallow_curve
end
end RoundBudget

