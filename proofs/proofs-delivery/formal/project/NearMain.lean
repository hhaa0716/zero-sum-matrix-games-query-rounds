import NearExpectedModel
import NearRates

/-! Near-linear entry budgets on binary matrices, with separate search
and estimation guarantees for every sufficiently large dimension. -/
namespace Paper01.NearMain
open MeasureTheory NearModel NearRates Paper01.Near.Ceil
universe u

theorem fixed_depth : FixedDepth.{u} := NearExpectedModel.for_fixed_depth

variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)]

/-- Full saddle gap s or value error s/2. Ordinary regret s or value error s.
Each alternative alone forces the corresponding necessary batch count. -/
theorem nearlinear_batches {s : ℝ} (hs : 0<s) (hs1 : s<1/4)
    {B : ℕ→ℕ} {q : ℕ→ℝ} (hq : NearLinear q) :
    (Strong μ s B q → ∃ N : ℕ, ∀ n ≥ N, 2*⌈1/s⌉₊-2 ≤ B n) ∧
    (Ordinary μ s B q → ∃ N : ℕ, ∀ n ≥ N, 2*⌈1/(2*s)⌉₊-2 ≤ B n) :=
  ⟨strong_batches μ fixed_depth hs hs1 hq, ordinary_batches μ fixed_depth hs hs1 hq⟩

/-- The continuous lower bound displayed beside the integer bound in the paper. -/
theorem strong_real_batches {s : ℝ} (hs : 0<s) (hs1 : s<1/4)
    {B : ℕ→ℕ} {q : ℕ→ℝ} (hq : NearLinear q) (h : Strong μ s B q) :
    ∃ N : ℕ, ∀ n≥N, 2/s-2 ≤ (B n:ℝ) := by
  obtain ⟨N,hN⟩ := (nearlinear_batches μ hs hs1 hq).1 h
  obtain ⟨_,_,heq,hreal⟩ := precision hs (by linarith)
  refine ⟨N,fun n hn => hreal.trans ?_⟩
  have hnat : 2*forPrecision s ≤ B n := by rw [heq]; exact hN n hn
  exact_mod_cast hnat

/-- Entry cost when the number of batches is fixed in advance, r=floor(R/2)+1. -/
theorem specified_batches {s : ℝ} (hs : 0<s) (R : ℕ) (hR : 2≤R)
    (hτ : (forBatches R:ℝ)*s < 1) {B : ℕ→ℕ} {q : ℕ→ℝ}
    (cap : ∀ n, B n≤R) (h : Strong μ s B q) :
    PowerLower q (1+1/(forBatches R:ℝ)) := by
  have H := batches hR
  exact strong_power μ fixed_depth H.1 hs hτ (fun n => (cap n).trans H.2) h

/-- For each fixed C, maintaining floor(C/sqrt(s)) batches at each small
fixed accuracy forces the stated polynomial increase in entries. -/
theorem square_root_batch_cost {C : ℝ} (hC : 0<C) :
    ∃ s₀>0, ∀ s : ℝ, 0<s → s<s₀ →
      ∀ {B : ℕ→ℕ} {q : ℕ→ℝ}, (∀ n, B n≤⌊C/Real.sqrt s⌋₊) →
        Strong μ s B q → PowerLower q (1+Real.sqrt s/(C/2+1)) := by
  obtain ⟨s₀,h₀,H⟩ := sqrt_batches hC
  refine ⟨s₀,h₀,?_⟩
  intro s hs hs' B q cap good
  obtain ⟨hR,_,_,hτ,he⟩ := H s hs hs'
  exact weaken_power (by linarith : 1+Real.sqrt s/(C/2+1) ≤ 1+1/(forBatches ⌊C/Real.sqrt s⌋₊:ℝ))
    (specified_batches μ hs _ hR hτ cap good)

theorem examples_one_percent {B : ℕ→ℕ} {q : ℕ→ℝ} :
    (NearLinear q → Strong μ (1/100) B q → ∃ N : ℕ, ∀ n≥N, 198 ≤ B n) ∧
    (NearLinear q → Ordinary μ (1/100) B q → ∃ N : ℕ, ∀ n≥N, 98 ≤ B n) ∧
    ((∀ n, B n≤19) → Strong μ (1/100) B q → PowerLower q (11/10)) ∧
    ((∀ n, B n≤197) → Strong μ (1/100) B q → PowerLower q (100/99)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro hq h
    simpa only [show 2*⌈1/(1/100:ℝ)⌉₊-2 = 198 by norm_num] using
      (nearlinear_batches μ (by norm_num : (0:ℝ)<1/100) (by norm_num) hq).1 h
  · intro hq h
    simpa only [show 2*⌈1/(2*(1/100):ℝ)⌉₊-2 = 98 by norm_num] using
      (nearlinear_batches μ (by norm_num : (0:ℝ)<1/100) (by norm_num) hq).2 h
  · intro cap good
    rw [← examples_at_one_percent.2.2.1]
    exact specified_batches μ (by norm_num : (0:ℝ)<1/100) 19 (by decide)
      (by norm_num [forBatches]) cap good
  · intro cap good
    rw [← examples_at_one_percent.2.2.2]
    exact specified_batches μ (by norm_num : (0:ℝ)<1/100) 197 (by decide)
      (by norm_num [forBatches]) cap good

#print axioms fixed_depth
#print axioms nearlinear_batches
#print axioms strong_real_batches
#print axioms specified_batches
#print axioms square_root_batch_cost
#print axioms examples_one_percent
end Paper01.NearMain



