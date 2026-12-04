import NearModel
import NearCeil
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! From the fixed-depth entry lower bound to the four stated accuracy
conventions, allowing batch caps and coin spaces to vary with dimension. -/
namespace Paper01.NearRates
open Filter MeasureTheory NearModel Paper01.Near.Ceil
universe u

/-- This interface is discharged on explicit binary matrices by NearExpectedModel. -/
def FixedDepth : Prop :=
  ∀ (r : ℕ), 2≤r → ∀ (t : Task) (ε : ℝ), 0<ε → (r:ℝ)*(factor t*ε)<1 →
    ∃ c>0, ∃ N : ℕ, ∀ n ≥ N, ∀ [NeZero n] (R : ℕ), R≤2*r-1 →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (q : ℝ),
        HasAlgorithm (n:=n) μ t ε R q → c*(n:ℝ)^(1+1/(r:ℝ))≤q

def Strong {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    (s : ℝ) (B : ℕ → ℕ) (q : ℕ → ℝ) :=
  Family μ .gap s B q ∨ Family μ .value (s/2) B q

def Ordinary {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    (s : ℝ) (B : ℕ → ℕ) (q : ℕ → ℝ) :=
  Family μ .ordinary s B q ∨ Family μ .value s B q

theorem small {q : ℕ → ℝ} (hq : NearLinear q) {d c : ℝ} (hd : 0<d) (hc : 0<c) :
    ∃ N : ℕ, ∀ n ≥ N, q n < c*(n:ℝ)^(1+d) := by
  obtain ⟨N,hN⟩ := hq (d/2) (by positivity)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(d/2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0<d/2)).comp tendsto_natCast_atTop_atTop
  obtain ⟨M,hM⟩ := eventually_atTop.1 (ht.eventually (eventually_gt_atTop (1/c)))
  refine ⟨max (max N M) 1, fun n hn => ?_⟩
  have h1 : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hpow := (div_lt_iff₀ hc).1 (hM n (by omega))
  have hp : 0 < (n:ℝ)^(1+d/2) := Real.rpow_pos_of_pos h1 _
  calc
    q n ≤ (n:ℝ)^(1+d/2) := hN n (by omega)
    _ < (n:ℝ)^(1+d/2) * ((n:ℝ)^(d/2)*c) := by simpa using mul_lt_mul_of_pos_left hpow hp
    _ = c*((n:ℝ)^(1+d/2)*(n:ℝ)^(d/2)) := by ring
    _ = c*(n:ℝ)^(1+d) := by
      rw [← Real.rpow_add h1, show (1+d/2)+(d/2)=1+d by ring]

variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)]

theorem forced (depth : FixedDepth.{u}) {r : ℕ} (hr : 2≤r) {t : Task} {ε : ℝ}
    (he : 0<ε) (hτ : (r:ℝ)*(factor t*ε)<1) {B : ℕ → ℕ} {q : ℕ → ℝ}
    (hq : NearLinear q) (h : Family μ t ε B q) : ∃ N : ℕ, ∀ n ≥ N, 2*r≤ B n := by
  obtain ⟨c,hc,N,hN⟩ := depth r hr t ε he hτ
  obtain ⟨M,hM⟩ := small hq (show 0<1/(r:ℝ) by positivity) hc
  refine ⟨max (max N M) 1, fun n hn => ?_⟩
  have hn0 : 0<n := by omega
  let _ : NeZero n := ⟨hn0.ne'⟩
  by_contra! hb
  exact (not_lt_of_ge (hN n (by omega) (B n) (by omega) (μ n) (q n) (h n hn0))) (hM n (by omega))

theorem power (depth : FixedDepth.{u}) {r : ℕ} (hr : 2≤r) {t : Task} {ε : ℝ}
    (he : 0<ε) (hτ : (r:ℝ)*(factor t*ε)<1) {B : ℕ → ℕ} {q : ℕ → ℝ}
    (cap : ∀ n, B n ≤ 2*r-1) (h : Family μ t ε B q) : PowerLower q (1+1/(r:ℝ)) := by
  obtain ⟨c,hc,N,hN⟩ := depth r hr t ε he hτ
  refine ⟨c,hc,max N 1,fun n hn => ?_⟩
  have hn0 : 0<n := by omega
  let _ : NeZero n := ⟨hn0.ne'⟩
  exact hN n (by omega) (B n) (cap n) (μ n) (q n) (h n hn0)

theorem strong_batches (depth : FixedDepth.{u}) {s : ℝ} (hs : 0<s) (hs1 : s<1/4)
    {B : ℕ → ℕ} {q : ℕ → ℝ} (hq : NearLinear q) (h : Strong μ s B q) :
    ∃ N : ℕ, ∀ n ≥ N, 2*⌈1/s⌉₊-2 ≤ B n := by
  obtain ⟨hr,hτ,heq,_⟩ := precision hs (by linarith)
  rw [← heq]
  rcases h with gap | value
  · exact forced μ depth hr hs (by simpa [factor] using hτ) hq gap
  · exact forced μ depth hr (half_pos hs) (by simpa only [factor, show (2:ℝ)*(s/2)=s by ring] using hτ) hq value

theorem ordinary_batches (depth : FixedDepth.{u}) {s : ℝ} (hs : 0<s) (hs1 : s<1/4)
    {B : ℕ → ℕ} {q : ℕ → ℝ} (hq : NearLinear q) (h : Ordinary μ s B q) :
    ∃ N : ℕ, ∀ n ≥ N, 2*⌈1/(2*s)⌉₊-2 ≤ B n := by
  obtain ⟨hr,hτ,heq,_⟩ := precision (show 0<2*s by positivity) (by linarith)
  rw [← heq]
  rcases h with search | value
  · exact forced μ depth hr hs (by simpa [factor] using hτ) hq search
  · exact forced μ depth hr hs (by simpa [factor] using hτ) hq value

theorem strong_power (depth : FixedDepth.{u}) {r : ℕ} (hr : 2≤r) {s : ℝ} (hs : 0<s)
    (hτ : (r:ℝ)*s<1) {B : ℕ→ℕ} {q : ℕ→ℝ} (cap : ∀ n, B n≤2*r-1)
    (h : Strong μ s B q) : PowerLower q (1+1/(r:ℝ)) := by
  rcases h with gap | value
  · exact power μ depth hr hs (by simpa [factor] using hτ) cap gap
  · exact power μ depth hr (half_pos hs) (by simpa only [factor, show (2:ℝ)*(s/2)=s by ring] using hτ) cap value

theorem weaken_power {q : ℕ→ℝ} {e f : ℝ} (he : f≤e) (h : PowerLower q e) : PowerLower q f := by
  obtain ⟨c,hc,N,hN⟩ := h
  refine ⟨c,hc,max N 1,fun n hn => ?_⟩
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (show 1 ≤ (n:ℝ) by exact_mod_cast (show 1≤n by omega)) he) hc.le).trans (hN n (by omega))

end Paper01.NearRates

