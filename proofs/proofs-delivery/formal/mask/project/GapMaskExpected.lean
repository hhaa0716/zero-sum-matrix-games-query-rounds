import GapMaskMain
import GapMaskWeightCost

/-! A worst-input expected cost bound for uniform first-tier certificates.
On successful paths the realized strip need only have size at least m. -/
open MeasureTheory
namespace Paper01.GapMaskExpected
open Adaptive GapMaskCube GapMaskMain GapMaskOracle Finset
open scoped Classical
noncomputable section
variable {I J Ω : Type*} [Fintype I] [Fintype J] [MeasurableSpace Ω] {H : ℕ}

theorem expected (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ask : Ω → Rule (I × J) ℚ) (R : ℕ)
    (report : Ω → History I J → Report I J H) (η : ℝ)
    (event : Bits I J → Set Ω) (meas : ∀ θ, MeasurableSet (event θ))
    (p q : ℝ) (win : ∀ θ, p ≤ μ.real (event θ))
    (good : ∀ θ ω, ω ∈ event θ → uniformWin ask R report η ω θ)
    (m : ℕ) (size : ∀ θ ω, ω ∈ event θ → m ≤ (report ω (record ask R ω θ)).strip.card)
    (finite : ∀ θ, Integrable (fun ω => (queryCount (record ask R ω θ):ℝ)) μ)
    (budget : ∀ θ, (∫ ω, (queryCount (record ask R ω θ):ℝ) ∂μ) ≤ q) :
    (m+1:ℝ)*p - 1 ≤ q := by
  classical
  let _ : DecidableEq (I × J) := Classical.decEq _
  let f (θ : Bits I J) (ω : Ω) := (event θ).indicator (fun _ => (1:ℝ)) ω
  let g (θ : Bits I J) (ω : Ω) : ℝ := queryCount (record ask R ω θ)
  let N : ℝ := 2^(Fintype.card (I × J))
  have hf (θ : Bits I J) : Integrable (f θ) μ :=
    (integrable_const (1:ℝ)).indicator (meas θ)
  have hg (θ : Bits I J) : Integrable (g θ) μ := finite θ
  have hl : Local (@table I J) some := by
    intro u v c eq
    simp only [table,eq c rfl]
  have point (ω : Ω) : ((m:ℝ)+1)*(∑ θ, f θ ω) ≤ (∑ θ, g θ ω)+N := by
    let S : Finset (Bits I J) := univ.filter (fun θ => ω ∈ event θ)
    have pay := GapMaskWeightCost.paid (ask ω) table some hl R
      (fun h => (report ω h).strip) S m
      (fun θ h => size θ ω (mem_filter.mp h).2) (by
        intro u hu v hv same c hc
        have gu := good u ω (mem_filter.mp hu).2
        have gv := good v ω (mem_filter.mp hv).2
        change record ask R ω u = record ask R ω v at same
        unfold uniformWin at gu gv
        rw [← same] at gv
        exact (report ω (record ask R ω u)).agree gu.1 gu.2 gv.2 c hc)
    have eq : (∑ θ, f θ ω) = (S.card:ℝ) := by simp [f,S,Set.indicator_apply]
    rw [eq]
    unfold N g record
    exact_mod_cast pay
  have lhs : N*p ≤ ∫ ω, ∑ θ, f θ ω ∂μ := by
    rw [integral_finsetSum _ (fun θ _ => hf θ)]
    calc N*p = ∑ _ : Bits I J, p := by simp [Bits,N,nsmul_eq_mul]
         _ ≤ _ := sum_le_sum fun θ _ => (win θ).trans_eq (integral_indicator_one (meas θ)).symm
  have rhs : (∫ ω, ∑ θ, g θ ω ∂μ) ≤ N*q := by
    rw [integral_finsetSum _ (fun θ _ => hg θ)]
    calc _ ≤ ∑ _ : Bits I J, q := sum_le_sum fun θ _ => budget θ
         _ = _ := by simp [Bits,N,nsmul_eq_mul]
  have gf := integrable_finsetSum univ fun θ _ => hg θ
  have ff := integrable_finsetSum univ fun θ _ => hf θ
  have mono := integral_mono (ff.const_mul ((m:ℝ)+1)) (gf.add (integrable_const N)) point
  change (∫ ω, ((m:ℝ)+1)*(∑ θ, f θ ω) ∂μ) ≤ (∫ ω, (∑ θ, g θ ω) + N ∂μ) at mono
  rw [integral_const_mul, integral_add gf (integrable_const N),integral_const] at mono
  simp only [probReal_univ, one_smul] at mono
  have pN : 0 < N := by dsimp [N]; positivity
  apply (le_of_mul_le_mul_left · pN)
  nlinarith only [mul_le_mul_of_nonneg_left lhs (by positivity : 0 ≤ (m:ℝ)+1), mono, rhs]

#print axioms expected
end
end Paper01.GapMaskExpected
