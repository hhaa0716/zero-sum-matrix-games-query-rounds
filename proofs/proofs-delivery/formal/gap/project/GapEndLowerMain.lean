import GapEndLowerFinite
import GapEndLowerCost
import GapEndLowerBand

/-! A binary value-estimation lower bound inside a shrinking one-sided
interval. Both the dimension and the constant in the algorithm's stated
budget are quantified before its tape space and its input-independent rule. -/
open MeasureTheory Filter
namespace Paper01.GapEndLowerMain
open GapEndLowerFinite GapEndLowerParam
universe u

theorem quantitative :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] (R : ℕ)
      {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (q : ℝ), (R:ℝ) ≤ Real.log N/(32*Real.log (Real.log N)) →
      EndpointAlgorithm μ N (Real.log N) (1/(Real.log N-1)) R q →
      (N:ℝ)*(Real.log N)^8/6912 ≤ q := by
  have limit := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventual_sharp,limit.eventually_ge_atTop (4:ℝ)] with N params hx
  change 4 ≤ Real.log (N:ℝ) at hx
  intro _ R Ω _ μ _ q batches alg
  obtain ⟨s,l,_,fit,_,den,sep⟩ := params
  have hp : 0 < s.m := by have hh:=s.radix; omega
  have hr := s.rpos
  let : NeZero (s.m^s.r) := ⟨(pow_pos hp _).ne'⟩
  have sr : s.r < s.m^s.r := by have hh:=s.twice; omega
  have stages : R ≤ 2*s.r-1 := by
    have le : R ≤ s.r := by exact_mod_cast batches.trans s.depth
    omega
  have top : 1/((s.r:ℝ)+l) ≤ 1/(Real.log N-1) :=
    one_div_le_one_div_of_le (by linarith) den
  have cnon : 0 ≤ collision s.m s.r := by unfold collision; positivity
  have a := comparison (sizes s.m s.r) (layers s) sr fit (by linarith : 0 < Real.log N)
    cnon (fun a ha => (ratios s a ha).le) sep top stages μ q alg
  exact normalize s hx a.1 a.2

theorem lower (C : ℝ) (_hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] (R : ℕ)
      {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (q : ℝ), q ≤ C*N*(Real.log N)^3 →
      EndpointAlgorithm μ N (Real.log N) (1/(Real.log N-1)) R q →
      Real.log N/(32*Real.log (Real.log N)) < R := by
  have limit := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [quantitative.{u},limit.eventually_gt_atTop (6912*C),
    limit.eventually_ge_atTop (1:ℝ)] with N h big hx
  change 6912*C < Real.log (N:ℝ) at big
  change 1 ≤ Real.log (N:ℝ) at hx
  intro _ R Ω _ μ _ q budget alg
  by_contra! few
  have cost := h R μ q few alg
  have hn : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hx' : 0 < Real.log N := by linarith
  have x5 : Real.log N ≤ (Real.log N)^5 := (le_self_pow₀ hx (by decide : (5:ℕ) ≠ 0))
  have diff := mul_lt_mul_of_pos_left (big.trans_le x5)
    (mul_pos hn (pow_pos hx' 3))
  nlinarith only [diff,budget,cost]

/-- Any fixed enlargement of the zero-query endpoint interval already
contains the full hard family for all sufficiently large dimensions. -/
theorem fixed_band (C D : ℝ) (hC : 0 ≤ C) (hD : 1 < D) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] (R : ℕ)
      {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (q : ℝ), q ≤ C*N*(Real.log N)^3 →
      EndpointAlgorithm μ N (Real.log N) (D/Real.log N) R q →
      Real.log N/(32*Real.log (Real.log N)) < R := by
  have limit := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [lower.{u} C hC,limit.eventually_ge_atTop (D/(D-1)),
    limit.eventually_gt_atTop (1:ℝ)] with N hard hbig hx
  change D/(D-1) ≤ Real.log (N:ℝ) at hbig
  change 1 < Real.log (N:ℝ) at hx
  intro _ R Ω _ μ _ q budget alg
  apply hard R μ q budget
  obtain ⟨ask,out,perf⟩ := alg
  refine ⟨ask,out,?_⟩
  intro A binary hv
  have top : 1/(Real.log N-1) ≤ D/Real.log N := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).2
    have growth := (div_le_iff₀ (sub_pos.mpr hD)).1 hbig
    nlinarith only [growth]
  exact perf A binary ⟨hv.1,hv.2.trans top⟩

#print axioms quantitative
#print axioms lower
#print axioms fixed_band
end Paper01.GapEndLowerMain
