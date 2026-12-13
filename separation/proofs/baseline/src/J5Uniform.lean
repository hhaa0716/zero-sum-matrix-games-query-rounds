import J5Finite
import J5Scale

namespace Matched.Center
open Real Filter MeasureTheory
noncomputable section
universe u
variable {n : ℕ} {s τ Q : ℝ}
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem coarse [NeZero n] (le : τ ≤ s) (hn : 10^17 ≤ (n:ℝ)) (hl : 1 ≤ log n)
    (big : 10^50*(log n)^8 ≤ (n:ℝ)) (hs : 0 < s) (hs1 : s < 1)
    (wide : 10^16 ≤ (n:ℝ)*s^2)
    (alg : Estimator n μ τ Q) :
    (1/10^50:ℝ)*((n:ℝ)/s^2)*(log (2+n*s^2)/log n)^7 ≤ Q := by
  have pn : 0 < (n:ℝ) := by linarith
  have pl : 0 < log n := by linarith
  let D := log (2+n*s^2)
  let θ := 1000000*D/(n*s^2)
  obtain ⟨hd,pt,sm,bound⟩ := markOK wide (rfl : D = _) (rfl : θ = _)
  have pd : 0 < D := by linarith
  have dl : D ≤ 4*log n := by
    have e : 2+n*s^2 ≤ (n:ℝ)^2 := by
      nlinarith [mul_le_of_le_one_right pn.le (show s^2 ≤ 1 by nlinarith)]
    have z := log_le_log (by positivity) e
    rw [log_pow] at z
    norm_num at z
    unfold D;linarith
  let u := 4*log n/D
  have hu : 1 ≤ u := (one_le_div pd).mpr dl
  have pu : 0 < u := by linarith
  have id : u*D = 4*log n := div_mul_cancel₀ _ pd.ne'
  have eq : log (2+n*s^2)/log n = 4/u := by
    change D/log n = _
    rw [div_eq_div_iff pl.ne' pu.ne',mul_comm D,id]
  let R := (n:ℝ)/(10^40*u^7*s^2)
  suffices R/20 ≤ Q by
    apply le_trans _ this
    rw [eq]
    unfold R
    field_simp
    norm_num
  obtain ⟨B,hb,bb,pr⟩ := narrow hu
  by_cases ok : 2*B*s ≤ 1/8
  · obtain ⟨P⟩ := pr n s hl hs
    have e : (n:ℝ)^(1/u) = exp (D/4) := by
      rw [Real.rpow_def_of_pos pn]
      congr 1
      field_simp
      linarith
    have he : θ ≤ 1/(n:ℝ)^(1/u) := by rwa [e]
    have H : Scale θ (2*B*s) := ⟨pt,sm,by positivity,ok⟩
    have z : 1000000*D = (n:ℝ)*θ*s^2 := by unfold θ;field_simp
    exact finite le P (by linarith) hs hs1.le H he rfl hd z.le (by unfold R;positivity)
      (growth pn hl big hs hd hu id hb bb rfl) alg
  · apply le_trans _ (linear (le.trans_lt hs1) alg)
    have u4 : u^4 ≤ u^7 := pow_le_pow_right₀ hu (by decide)
    have z : 1 ≤ (16000000*u^2*s)^2 :=
      one_le_pow₀ (by nlinarith [mul_le_mul_of_nonneg_right bb hs.le])
    have h : 1 ≤ 10^40*u^7*s^2 := by
      linarith only [z,mul_le_mul_of_nonneg_right u4 (sq_nonneg s),
        show 0 ≤ u^7*s^2 by positivity]
    unfold R
    exact (div_le_div_of_nonneg_right
      (div_le_self pn.le h) (by norm_num : (0:ℝ) ≤ 20)).trans (by linarith)

def rate (n : ℕ) (s : ℝ) := min ((n:ℝ)^2) ((n:ℝ)/s^2)*(log (2+n*s^2)/log n)^7

theorem uniform [NeZero n] (hn : 10^17 ≤ (n:ℝ)) (hl : 1 ≤ log n)
    (big : 10^50*(log n)^8 ≤ (n:ℝ)) (hs : 0 < s) (hs1 : s < 1)
    (alg : Estimator n μ s Q) :
    (1/10^66:ℝ)*rate n s ≤ Q := by
  have pn : 0 < (n:ℝ) := by linarith
  have pl : 0 < log n := by linarith
  obtain ⟨y,py,sy,y1,hy,hmin⟩ :
      ∃ y : ℝ, 0 < y ∧ s ≤ y ∧ y < 1 ∧ 10^16 ≤ (n:ℝ)*y^2 ∧
      min ((n:ℝ)^2) ((n:ℝ)/s^2) ≤ 10^16 * ((n:ℝ)/y^2) := by
    by_cases wide : 10^16 ≤ (n:ℝ)*s^2
    · refine ⟨s,hs,le_rfl,hs1,wide,(min_le_right ..).trans ?_⟩
      exact le_mul_of_one_le_left (by positivity) (by norm_num)
    let y := √(10^16/(n:ℝ))
    have py : 0 < y := by unfold y;positivity
    have z : y^2 = 10^16/(n:ℝ) := Real.sq_sqrt (by positivity)
    have hy : (n:ℝ)*y^2 = 10^16 := by rw [z];field_simp
    have sy : s ≤ y := by nlinarith [le_of_mul_le_mul_left (show (n:ℝ)*s^2 ≤ n*y^2 by linarith) pn]
    have y1 : y < 1 := by nlinarith [le_of_mul_le_mul_left (show (n:ℝ)*y^2 ≤ n*(1/2:ℝ) by linarith) pn]
    refine ⟨y,py,sy,y1,hy.ge,(min_le_left ..).trans_eq ?_⟩
    rw [z];field_simp
  have pos : 0 ≤ log (2+n*s^2) := log_nonneg (by linarith [show 0 ≤ (n:ℝ)*s^2 by positivity])
  have lg : log (2+n*s^2) ≤ log (2+n*y^2) := log_le_log (by positivity)
    (by gcongr)
  refine le_trans ?_ (coarse sy hn hl big py y1 hy alg)
  unfold rate
  rw [←mul_assoc]
  apply mul_le_mul _ (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right lg pl.le) _) (by positivity) (by positivity)
  linarith

theorem value_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ (s : ℝ),
      0 < s → s < 1 → ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] {Q : ℝ}, Halting n μ s Q → c*rate n s ≤ Q := by
  refine ⟨1/10^66,by positivity,?_⟩
  filter_upwards [largeN,eventually_ge_atTop 1] with n h hn
  let : NeZero n := ⟨by omega⟩
  intro s hs hs1 Ω m μ p Q run
  exact uniform h.1 h.2.1 h.2.2 hs hs1 (halting run)

#print axioms coarse
#print axioms uniform
#print axioms value_lower
end
end Matched.Center