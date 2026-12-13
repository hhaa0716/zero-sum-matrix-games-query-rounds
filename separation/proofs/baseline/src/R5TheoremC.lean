import R5Curve
import R5Depth
import E3Growth

namespace RoundBudget
open Real MeasureTheory Paper01 Paper01.FirstReadNormalForm BinaryReduction.WholeWindow
open scoped Classical
noncomputable section
variable {n R h L m : ℕ} {s p q a : ℝ} {D : InputClass} {task : Task}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

open Filter

/-- Per-row threshold. RangeProof.F already includes the factor n. -/
def threshold (n : ℕ) (t : Task) (s : ℝ) :=
  match t with
  | .value => 1/s^2
  | _ => RangeProof.F n s / n

theorem log_in_D (hn : 1200 ≤ log (n:ℝ)) (hn6 : 6 < (n:ℝ))
    (he : 300 ≤ log (log n)) (hs : 2*log (log n)/log n ≤ s) (hs2 : s<1/2) :
    log (n:ℝ) ≤ RangeProof.D n s := by
  obtain ⟨sp,sN,_⟩ := base_conditions hn hs
  have np : 0<(n:ℝ) := by linarith
  have xp : 0 < log (n:ℝ) := by linarith
  have x3 : (log (n:ℝ))^3 ≤ n := by
    rw [←log_le_log_iff (by positivity) np,log_pow]
    push_cast
    nlinarith only [he,logs_small he xp,sq_nonneg (log (log (n:ℝ)))]
  unfold RangeProof.D
  apply le_min
  · have a := pow_le_pow_left₀ zero_le_one sN 2
    have b := mul_le_mul_of_nonneg_left a xp.le
    have c := mul_le_mul_of_nonneg_right x3 (sq_nonneg s)
    linarith only [b,c]
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : s^2 ≤ 1) xp.le]

theorem threshold_bound (hn : 1200 ≤ log (n:ℝ)) (hn6 : 6 < (n:ℝ))
    (he : 300 ≤ log (log n)) (hs : 2*log (log n)/log n ≤ s) (hs2 : s<1/2)
    (h : threshold n task s ≤ q) :
    1 ≤ q ∧ 1/s ≤ q ∧ (task = .value ∨ log (log n) ≤ q) := by
  have sp := (base_conditions hn hs).1
  have u : 1 ≤ 1/s := (le_div_iff₀ sp).mpr (by linarith)
  have v : 1/s ≤ 1/s^2 := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  by_cases b : task = .value
  · subst task
    change 1/s^2 ≤ q at h
    exact ⟨u.trans (v.trans h),v.trans h,Or.inl rfl⟩
  have a := log_in_D hn hn6 he hs hs2
  have x : log (log n) ≤ log (1 + RangeProof.D n s) :=
    log_le_log (by linarith) (by linarith)
  have eq : threshold n task s = 1/s^2 * log (1+RangeProof.D n s) := by
    have np : (n:ℝ) ≠ 0 := by linarith
    cases task <;> first | contradiction | unfold threshold RangeProof.F;field_simp
  rw [eq] at h
  have y := mul_le_mul_of_nonneg_left (show 1 ≤ log (1+RangeProof.D n s) by linarith)
    (show 0 ≤ 1/s^2 by positivity)
  have w := mul_le_mul_of_nonneg_right (u.trans v) (by linarith : 0 ≤ log (1+RangeProof.D n s))
  exact ⟨by linarith,by linarith,Or.inr (by linarith)⟩

/-- Three tasks and both domains, at the actual specified budget n*q. -/
theorem converseC [NeZero n] (hn : 1200 ≤ log (n:ℝ)) (hn6 : 6 < (n:ℝ))
    (he : 300 ≤ log (log n)) (hs : 2*log (log n)/log n ≤ s) (hs2 : s<1/2)
    (hq : threshold n task s ≤ q) (hq1 : q ≤ (n:ℝ)*s^2/1000)
    (alg : FirstReadAlgorithm (n:=n) μ D task s R (n*q)) :
    (depth n q:ℝ) / exponentCost n s q ≤ 24576*R := by
  obtain ⟨sp,sN,_⟩ := base_conditions hn hs
  obtain ⟨q1,qs,w⟩ := threshold_bound hn hn6 he hs hs2 hq
  have rad : s ≤ exponentCost n s q := by
    apply (Real.le_sqrt sp.le (mul_nonneg sp.le (sp.le.trans (le_max_left ..)))).mpr
    rw [sq]; exact mul_le_mul_of_nonneg_left (le_max_left ..) sp.le
  rw [div_le_iff₀ (sp.trans_le rad)]
  have a := uniform_curve hn hn6 hs hs2 q1 hq1 alg
  by_cases hd : depth n q < 256
  · linarith only [a,show (depth n q:ℝ) < 256 by exact_mod_cast hd]
  by_cases high : log (log n) ≤ q
  · linarith only [a,shallow_curve hn hn6 hs hs2 q1 hq1 high alg]
  obtain rfl := w.resolve_right high
  have z := tiny hn (by linarith) he sp hs2 sN q1 qs (le_of_not_ge high) (le_of_not_gt hd) alg
  linarith only [a,z,mul_le_mul_of_nonneg_left rad (Nat.cast_nonneg (α:=ℝ) R)]

theorem theoremC_lower :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (D : InputClass) (t : Task) (s q : ℝ),
      2*log (log n)/log n ≤ s → s < 1/2 → threshold n t s ≤ q → q ≤ (n:ℝ)*s^2/1000 →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (R : ℕ),
      FirstReadAlgorithm (n:=n) μ D t s R (n*q) →
      (depth n q:ℝ) / exponentCost n s q ≤ 24576*R := by
  have x : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [x.eventually (eventually_ge_atTop 1200),eventually_gt_atTop (6:ℕ),
    (tendsto_log_atTop.comp x).eventually (eventually_ge_atTop 300)] with n hn hn6 he
  intro _ D task s q hs hs2 hq hq1 Ω _ μ _ R alg
  exact converseC hn (by exact_mod_cast hn6) he hs hs2 hq hq1 alg

#print axioms threshold_bound
#print axioms converseC
#print axioms theoremC_lower
end
end RoundBudget

