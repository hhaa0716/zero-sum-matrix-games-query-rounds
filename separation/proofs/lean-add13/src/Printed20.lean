import SharpCost
import ParamA
import SpareScale
import PriComplete
import HybFinal
import ChargeMain
import VSepApply
import V2Theorem
import RatioMaximum

/-! Theorem 20 following the printed split exactly. The middle proof
    and the fine-scale enlargement below are adapted from the locked
    Sharp20 and SharpExtend. The coarse branch uses Theorem 10 at 1/4. -/
namespace Matched.Center
open Real Filter MeasureTheory
noncomputable section
universe u

theorem paperSplit {n : ℕ} {s Q : ℝ} {B c d : ℝ} (b : 1 ≤ B) (hc : 0 < c)
    (hd : 0 < d) (hB : B^2 ≤ (n:ℝ)) (hn : 10^17 ≤ (n:ℝ)) (hl : 1 ≤ log n)
    (hs : 0 < s) (hs1 : s < 1)
    (coarse : (n:ℝ)^(-(1/4:ℝ)) ≤ s → d*((n:ℝ)/s^2) ≤ Q)
    (mid : ∀ y : ℝ, s ≤ y → 0 < y → y < 1 → B ≤ (n:ℝ)*y^2 →
      ((n:ℝ)*y^2)^2 ≤ (n:ℝ) → c*((n:ℝ)/y^2)*(log (2+n*y^2)/log n) ≤ Q) :
    min (c/B) (d/2) * sharpRate n s ≤ Q := by
  have pb : 0 < B := by linarith
  have pn : 0 < (n:ℝ) := by linarith
  have pl : 0 < log n := by linarith
  have pos : 0 ≤ log (2+n*s^2) := log_nonneg (by linarith [show 0 ≤ (n:ℝ)*s^2 by positivity])
  unfold sharpRate
  by_cases hi : ((n:ℝ)*s^2)^2 ≤ (n:ℝ)
  · obtain ⟨y,py,sy,y1,hy,yhi,hmin⟩ :
        ∃ y : ℝ, 0 < y ∧ s ≤ y ∧ y < 1 ∧ B ≤ (n:ℝ)*y^2 ∧ ((n:ℝ)*y^2)^2 ≤ (n:ℝ) ∧
        min ((n:ℝ)^2) ((n:ℝ)/s^2) ≤ B * ((n:ℝ)/y^2) := by
      by_cases wide : B ≤ (n:ℝ)*s^2
      · exact ⟨s,hs,le_rfl,hs1,wide,hi,(min_le_right ..).trans
          (le_mul_of_one_le_left (by positivity) b)⟩
      let y := √(B/(n:ℝ))
      have py : 0 < y := by unfold y;positivity
      have z : y^2 = B/(n:ℝ) := Real.sq_sqrt (by positivity)
      have hy : (n:ℝ)*y^2 = B := by rw [z];field_simp
      have sy : s ≤ y := by nlinarith [le_of_mul_le_mul_left (show (n:ℝ)*s^2 ≤ n*y^2 by linarith) pn]
      have y1 : y < 1 := by nlinarith [le_of_mul_le_mul_left (show (n:ℝ)*y^2 ≤ n*(1/2:ℝ) by nlinarith [sq_nonneg (B-1)]) pn]
      refine ⟨y,py,sy,y1,hy.ge,by rwa [hy],(min_le_left ..).trans_eq ?_⟩
      rw [z];field_simp
    have lg : log (2+n*s^2) ≤ log (2+n*y^2) := log_le_log (by positivity) (by gcongr)
    refine le_trans ?_ (mid y sy py y1 hy yhi)
    rw [←mul_assoc]
    apply mul_le_mul _ (div_le_div_of_nonneg_right lg pl.le) (by positivity) (by positivity)
    refine (mul_le_mul (min_le_left _ _) hmin (by positivity) (by positivity)).trans_eq ?_
    field_simp
  · have lo : (n:ℝ)^(-(1/4:ℝ)) ≤ s := by
      apply (log_le_log_iff (rpow_pos_of_pos pn _) hs).mp
      have v := log_le_log pn (le_of_not_ge hi)
      rw [log_pow,log_mul pn.ne' (by positivity),log_pow] at v
      rw [log_rpow pn]
      norm_num at v
      linarith
    have hiL : log (2+n*s^2)/log n ≤ 2 := by
      apply (div_le_iff₀ pl).mpr
      have bound : 2+(n:ℝ)*s^2 ≤ (n:ℝ)^2 := by
        have le := mul_le_mul_of_nonneg_left (show s^2≤1 by nlinarith) pn.le
        nlinarith [sq_nonneg ((n:ℝ)-2)]
      have g := log_le_log (by positivity) bound
      rw [log_pow] at g
      norm_num at g
      exact g
    refine le_trans ?_ (coarse lo)
    refine (mul_le_mul (min_le_right _ _)
      (mul_le_mul (min_le_right _ _) hiL (by positivity) (by positivity))
      (by positivity) (by positivity)).trans_eq ?_
    ring

theorem by_theorem10 :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ (s : ℝ), 0 < s → s < 1 →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] {Q : ℝ}, Estimator n μ s Q → c*sharpRate n s ≤ Q := by
  obtain ⟨d,hd,h10⟩ := Matched.core.{u} (show (1:ℝ)/4<1/2 by norm_num)
  have pos := midPos
  have wp := lt_of_lt_of_le zero_lt_one widePos
  refine ⟨min (midCoeff/wideCut) (d/2),by positivity,?_⟩
  filter_upwards [largeN,eventually_ge_atTop 1,eventuallyWide,paramA,spareGrowth,h10]
    with n hn one hwide pa pb low
  let : NeZero n := ⟨by omega⟩
  have h100 : 100 ≤ (n:ℝ) := by linarith [hn.1]
  have pn : 0 < (n:ℝ) := by linarith
  intro τ ht ht1 Ω m μ prob Q alg
  refine paperSplit widePos midPos hd hwide hn.1 hn.2.1 ht ht1 (fun ht' => low τ ht' ht1 μ alg) ?_
  intro s le hs hs1 wide hi
  obtain ⟨hd,dl,_,htheta,scale,rad,hr,hH⟩ := pa s hs hs1 wide hi
  obtain ⟨hf,hz,hg⟩ := pb s hs hs1 wide hi
  let θ := 1000000*log (2+n*s^2)/(n*s^2)
  let H := threshold n s
  let R := H/(10^20*s^2)
  have full : 0 ≤ R := by unfold R; exact div_nonneg hH.le (by positivity)
  have mark : 1000000*log (2+n*s^2) ≤ (n:ℝ)*θ*s^2 := by
    unfold θ
    exact le_of_eq (by field_simp)
  have h16 : 10^16 ≤ (n:ℝ)*s^2 :=
    le_trans (by unfold wideCut;linarith [exp_pos (10^6)]) wide
  obtain ⟨ι,fin,⟨P⟩⟩ := priors hs (by positivity : 0 < (n:ℝ)*s^2) rfl hd dl htheta rad
  rw [midEq hn.2.1 hs]
  refine sepConverse (R:=R) P scale le hs hs1.le hr h16 mark ?_ alg
  intro t ok
  have hw := charge_main P P.weak (Or.inl rfl) ok scale hs rfl h16 hH hf (Nat.floor_le full)
  have hv := charge_main P P.strong (Or.inr rfl) ok scale hs rfl h16 hH hf (Nat.floor_le full)
  have hm := (weighted_hybrid P.b P.weak P.strong ok scale hH hf P.bound P.matched).trans
    (ratioSmall h100 (Nat.le_ceil _) hg hz)
  rw [abs_le] at hw hv hm ⊢
  constructor <;> linarith only [hw,hv,hm]

#print axioms paperSplit
#print axioms by_theorem10
end
end Matched.Center

namespace Review.Manuscript.Printed
open Matched.Center Filter Real Complexity BinaryReduction.WholeWindow
noncomputable section

theorem lower : Ratio.ValueBound := by
  obtain ⟨c,hc,h⟩ := by_theorem10.{0}
  refine ⟨c,hc,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with n hn one
  let : NeZero n := ⟨by omega⟩
  intro P hp D s hs hs1
  refine opt_lower hp hs ?_
  intro q alg
  obtain ⟨Ω,m,μ,p,a⟩ := toValue alg
  let := m
  let := p
  exact hn s hs hs1 μ a

theorem theorem20 :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ D : InputClass,
      ∀ s : ℝ, 0 < s → s < 1 →
      c * (min ((n:ℝ)^2) (n/s^2) * (log (2+n*s^2) / log n)) ≤ Q n D .value s := by
  obtain ⟨c,hc,h⟩ := lower
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with n hn
  intro _ D s hs hu
  exact hn terminates sandwich D s hs hu

theorem maximum_separation : Ratio.MaximumSeparation := Ratio.maximum_of_value_bound lower

#print axioms theorem20
#print axioms maximum_separation
end
end Review.Manuscript.Printed
