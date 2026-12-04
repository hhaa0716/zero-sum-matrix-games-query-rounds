import FrontBitRateCore
import FrontBitFinite
import FrontGlobalRate

/-! Binary zero-sum matrices have the full work--batch interpolation law.
All three tasks can be requested separately. The pointwise obstruction holds
in every sufficiently large dimension for arbitrary private probability spaces. -/
namespace Paper01.FrontBitRates
open BinaryReduction.WholeWindow FrontBitRateCore MeasureTheory
universe u
noncomputable section

private theorem finite_block {h L : ℕ} (hh : 0<h) (hL : 0<L) {s : ℝ}
    (hs : s<1/(2*(h:ℝ)*((h:ℝ)*L+1))) : FiniteBlock.{u} h L s 288 := by
  obtain ⟨M,hard⟩ := FrontBitFinite.threshold.{u} h L hh hL s hs
  refine ⟨M,?_⟩
  intro m hm hm2 R hr t q Ω _ μ _ _
  exact hard m hm hm2 R hr t q μ

theorem every_dimension (h L : ℕ) (hh : 0<h) (hL : 0<L) (s : ℝ)
    (hs : s<1/(2*(h:ℝ)*((h:ℝ)*L+1))) :
    ∃ c : ℝ, 0<c ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ [NeZero n] (R : ℕ), R ≤ h*L →
      ∀ (t : Task) {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (q : ℝ), HasAlgorithm (n:=n) μ .binary t s R q →
        c*(n:ℝ)^(1+1/(L:ℝ)) ≤ q :=
  every_dimension_of_block hh hL (by norm_num : (0:ℝ)<288) (finite_block hh hL hs)

theorem block_strict (t : Task) {a s : ℝ} {R : ℕ} (run : Feasible.{u} t a s R)
    (h L : ℕ) (hh : 0<h) (hL : 0<L) (ha : a<1/(L:ℝ))
    (hs : s<1/(2*(h:ℝ)*((h:ℝ)*L+1))) : h*L<R :=
  step_of_block hh hL (by norm_num : (0:ℝ)<288) (finite_block hh hL hs) ha run

theorem uniform_lower_all (t : Task) (a s : ℝ) (hs : 0<s)
    (bound : max a s ≤ 1/8) (R : ℕ) (run : Feasible.{u} t a s R) :
    1/(12*Real.sqrt (s*max a s)) < (R:ℝ) :=
  FrontGeneral.batch_lower hs bound R (fun h L hh _ => block_strict t run h L hh (by omega))

theorem global_lower (t : Task) {a s : ℝ} (ha1 : a<1) (hs : 0<s) (hs8 : s≤1/8)
    (R : ℕ) (run : Feasible.{u} t a s R) :
    1/(24*Real.sqrt (s*max a s)) < (R:ℝ) := by
  by_cases small : a ≤ 1/8
  · have pos : 0 < Real.sqrt (s*max a s) := Real.sqrt_pos.mpr
      (mul_pos hs (hs.trans_le (le_max_right ..)))
    apply lt_of_le_of_lt _ (uniform_lower_all t a s hs (max_le small hs8) R run)
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    linarith
  · obtain ⟨h,hh,prec,bound⟩ := FrontSingleLayer.parameters hs hs8
    have lim := block_strict t run h 1 hh (by decide) (by simpa using ha1) (by simpa using prec)
    have greater : (h:ℝ) < R := by exact_mod_cast (show h < R by simpa using lim)
    exact (FrontSingleLayer.comparison (le_of_not_ge small) hs).trans_lt (bound.trans_lt greater)

theorem global_upper (t : Task) {a s : ℝ} (ha : 0≤a) (ha1 : a≤1) (hs : 0<s) (hs1 : s≤1) :
    ∃ R : ℕ, Feasible.{0} t a s R ∧ (R:ℝ) ≤ 2322/Real.sqrt (s*max a s) := by
  obtain ⟨R,run,cap⟩ := FrontGlobalRate.global_upper t ha ha1 hs hs1
  exact ⟨R,restrict run,cap⟩

theorem critical_lower_all (t : Task) (k : ℕ) (hk : 8≤k) (R : ℕ)
    (run : Feasible.{u} t (1/(k:ℝ)) (1/(k:ℝ)^2) R) :
    (k:ℝ)*Real.sqrt k/12 < (R:ℝ) :=
  FrontGeneral.critical_all k hk R (fun h L hh _ => block_strict t run h L hh (by omega))

#print axioms every_dimension
#print axioms critical_lower_all
end
end Paper01.FrontBitRates

