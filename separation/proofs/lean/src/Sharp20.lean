import SharpCost
import ParamA
import SpareScale
import PriComplete
import HybFinal
import ChargeMain
import VSepApply

/-! Uniform value lower bound, manuscript Theorem 20. All distributions
and all scale choices are constructed below or in its imports. -/
namespace Matched.Center
open Real Filter MeasureTheory
noncomputable section
universe u

theorem sharpEstimator :
    ∀ᶠ n : ℕ in atTop, ∀ (s : ℝ), 0 < s → s < 1 →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] {Q : ℝ}, Estimator n μ s Q → mainCoeff*sharpRate n s ≤ Q := by
  filter_upwards [largeN,eventually_ge_atTop 1,eventuallyWide,paramA,spareGrowth]
    with n hn one hwide pa pb
  let : NeZero n := ⟨by omega⟩
  have h100 : 100 ≤ (n:ℝ) := by linarith [hn.1]
  have pn : 0 < (n:ℝ) := by linarith
  intro τ ht ht1 Ω m μ prob Q alg
  refine sharpExtend widePos midPos hwide hn.1 hn.2.1 hn.2.2 ht ht1 ?_ alg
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

theorem sharp_halting :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ (s : ℝ),
      0 < s → s < 1 → ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] {Q : ℝ}, Halting n μ s Q → c*sharpRate n s ≤ Q := by
  refine ⟨mainCoeff,mainPos,?_⟩
  filter_upwards [sharpEstimator.{u}] with n h
  intro s hs hs1 Ω m μ p Q run
  exact h s hs hs1 μ (halting run)

#print axioms sharp_halting
end
end Matched.Center

namespace Complexity
open Matched.Center Filter Real
noncomputable section

theorem sharp_centered_value :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ P, Between P → ∀ D s, 0<s → s<1 →
      c*(min ((n:ℝ)^2) (n/s^2)*(log (2+n*s^2)/log n)) ≤
        optimum P n D .value s := by
  refine ⟨mainCoeff,mainPos,?_⟩
  filter_upwards [sharpEstimator,eventually_ge_atTop (1:ℕ)] with n h hn
  let : NeZero n := ⟨by omega⟩
  intro P hp D s hs hs1
  refine opt_lower hp hs ?_
  intro q alg
  obtain ⟨Ω,m,μ,p,a⟩ := toValue alg
  let := m
  let := p
  exact h s hs hs1 μ a

#print axioms sharp_centered_value
end
end Complexity
