import GuardExpected
import GuardScale
import NearRates

/-! The guarded family in the original randomized entry-query model.
At most `2*r` batches incur an entry exponent `1+1/(r+1)`; the lower
bound holds for every sufficiently large dimension. -/
namespace Paper01.GuardForced
open MeasureTheory NearModel NearExpectedRates

theorem for_fixed_depth (r : ℕ) (hr : 0 < r) (s : ℝ) (slack : (r:ℝ)*s < 1) :
    ∃ c > (0:ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ [NeZero n] (R : ℕ), R≤2*r →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (q : ℝ),
        (HasAlgorithm (n:=n) μ .value (s/2) R q ∨ HasAlgorithm (n:=n) μ .gap s R q) →
        c*(n:ℝ)^(1+1/((r+1:ℕ):ℝ)) ≤ q := by
  obtain ⟨N,hN⟩ := eventually_dimension (Nat.zero_lt_succ r) (sub_pos.mpr slack)
  refine ⟨1/(1152*((r+1:ℕ):ℝ)),by positivity,N,?_⟩
  intro n hn _ R hR Ω _ μ _ q alg
  let dim := hN n hn
  have fit := dim.fit
  have H := GuardExpected.comparison (GuardScale.thresholds dim hr) (GuardScale.inner dim hr)
    (GuardScale.fit dim) (by omega) R hR s _ dim.nonnegative (GuardScale.first dim)
    (GuardScale.ratios dim) slack (GuardScale.tail dim hr) μ q alg
  exact conclude dim H.1 H.2

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)]

theorem forced (r : ℕ) (hr : 0<r) (s : ℝ) (slack : (r:ℝ)*s < 1)
    {B : ℕ → ℕ} {q : ℕ → ℝ} (hq : NearLinear q) (h : NearRates.Strong μ s B q) :
    ∃ N : ℕ, ∀ n ≥ N, 2*r+1 ≤ B n := by
  obtain ⟨c,hc,N,hN⟩ := for_fixed_depth r hr s slack
  obtain ⟨M,hM⟩ := NearRates.small hq (show (0:ℝ)<1/((r+1:ℕ):ℝ) by positivity) hc
  refine ⟨max (max N M) 1,fun n hn => ?_⟩
  have hn' : 0<n := by omega
  let _ : NeZero n := ⟨hn'.ne'⟩
  by_contra! hB
  have run : HasAlgorithm (n:=n) (μ n) .value (s/2) (B n) (q n) ∨
      HasAlgorithm (n:=n) (μ n) .gap s (B n) (q n) := by
    rcases h with gap | val
    · exact Or.inr (gap n hn')
    · exact Or.inl (val n hn')
  exact (not_lt_of_ge (hN n (by omega) (B n) (by omega) (μ n) (q n) run)) (hM n (by omega))

/-- Both tasks independently require at least one more batch than the
unguarded shell lower bound, even with arbitrary private tapes. -/
theorem strong_batches {s : ℝ} (hs : 0<s) (hs4 : s<1/4)
    {B : ℕ → ℕ} {q : ℕ → ℝ} (hq : NearLinear q) (h : NearRates.Strong μ s B q) :
    ∃ N : ℕ, ∀ n ≥ N, 2*⌈1/s⌉₊-1 ≤ B n := by
  obtain ⟨hr,slack,_,_⟩ := Near.Ceil.precision hs (by linarith)
  have eq : 2*Near.Ceil.forPrecision s+1 = 2*⌈1/s⌉₊-1 := by
    unfold Near.Ceil.forPrecision at hr ⊢
    omega
  rw [←eq]
  exact forced μ _ (by omega) s slack hq h

theorem one_percent {B : ℕ → ℕ} {q : ℕ → ℝ} (hq : NearLinear q)
    (h : NearRates.Strong μ (1/100) B q) : ∃ N : ℕ, ∀ n ≥ N, 199 ≤ B n := by
  convert strong_batches μ (s := 1/100) (by norm_num) (by norm_num) hq h using 1
  norm_num

#print axioms for_fixed_depth
#print axioms strong_batches
#print axioms one_percent
end Paper01.GuardForced
