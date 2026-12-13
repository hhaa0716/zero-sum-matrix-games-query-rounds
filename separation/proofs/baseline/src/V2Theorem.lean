import V2Fine
import V2Scale
import V2Linear

/-! Section 6: uniform value-estimation lower bound with no deterministic
round cap. Both the finite-horizon public API and the stable-output model
below are covered. The dimension threshold is independent of s, the
probability space, and the algorithm. -/
namespace Matched
open Filter Finset Real Paper01.FirstReadNormalForm MeasureTheory
noncomputable section
universe u

/-- A run may halt at a different step on every board and tape. After
halting it can issue empty batches and return the same answer forever.
The assertion only concerns eventual cost and output, so even internal
cached replays are harmless. -/
def Halting (n : ℕ) {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) (s Q : ℝ) : Prop :=
  ∃ (ask : Ω → RuleB n) (out : Ω → Hist n → ℝ)
    (z : Ω → Board n → ℝ) (c : Ω → Board n → ℕ),
    (∀ w A, ∃ t, ∀ k : ℕ, t ≤ k →
      out w (history (ask w) k A) = z w A ∧ Reads (ask w) k A = c w A) ∧
    ∀ A : Board n,
      Integrable (fun w => (c w A:ℝ)) μ ∧ (∫ w, (c w A:ℝ) ∂μ) ≤ Q ∧
      MeasurableSet {w | |z w A - value A| ≤ s/2} ∧
      (2/3:ℝ) ≤ μ.real {w | |z w A - value A| ≤ s/2}

theorem halting {n : ℕ} {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {s Q : ℝ}
    (h : Halting n μ s Q) : Estimator n μ s Q := by
  classical
  obtain ⟨ask,out,z,c,stops,success⟩ := h
  choose t ht using stops
  let T (w : Ω) := univ.sup (t w)
  have e (w : Ω) (A : Board n) := ht w A (T w) (le_sup (mem_univ A))
  refine ⟨ask,out,T,?_⟩
  intro A
  simp only [(fun w => (e w A).1),(fun w => (e w A).2)]
  exact success A

theorem core {α : ℝ} (hα : α < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ (s : ℝ),
      (n:ℝ)^(-α) ≤ s → s < 1 → ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] {Q : ℝ}, Estimator n μ s Q → c*(n/s^2) ≤ Q := by
  let δ := (1-2*α)/2
  have hd : 0 < δ := by unfold δ;linarith
  obtain ⟨B,hB,hP⟩ := matched_priors hd
  let a : ℝ := min (1/2) (1/(16*B))
  have ha : 0 < a := by unfold a; positivity
  let c : ℝ := min (1/(20*10^9*B^4)) (a^2/3)
  refine ⟨c,by unfold c;positivity,?_⟩
  filter_upwards [scales hα hB] with n hn
  intro inst s hmin hs1 Ω m μ p Q alg
  obtain ⟨h10,hlog,hscale⟩ := hn
  have hs : 0 < s := (Real.rpow_pos_of_pos (by linarith : 0 < (n:ℝ)) _).trans_le hmin
  by_cases small : s ≤ a
  · have h1 : s ≤ 1/2 := small.trans (min_le_left ..)
    have h2 : s ≤ 1/(16*B) := small.trans (min_le_right ..)
    have hr : 2*B*s ≤ 1/8 := by
      rw [le_div_iff₀ (by positivity : 0 < 16*B)] at h2
      nlinarith
    obtain ⟨hw,hm,he⟩ := hscale s hmin
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity : 0 ≤ (n:ℝ)/s^2)).trans
      (fine hB hP h10 hlog hs h1 hr hw hm he alg)
  · have hle : c ≤ s^2/3 := (min_le_right _ _).trans (by nlinarith)
    calc
      _ ≤ (s^2/3)*((n:ℝ)/s^2) := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = (n:ℝ)/3 := by field_simp
      _ ≤ _ := linear hs1 alg

/-- Full no-round-cap lower bound, actual binary matrix entries and private
randomness, arbitrary per-board stopping times and first-read expectation. -/
theorem value_lower {α : ℝ} (hα : α < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ (s : ℝ),
      (n:ℝ)^(-α) ≤ s → s < 1 → ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] {Q : ℝ}, Halting n μ s Q → c*(n/s^2) ≤ Q := by
  obtain ⟨c,hc,h⟩ := core.{u} hα
  refine ⟨c,hc,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with n b hn
  let : NeZero n := ⟨by omega⟩
  intro s hs hs1 Ω m μ p Q run
  exact b s hs hs1 μ (halting run)

/-- Finite-batch specialization to the original released formal model, on
both input classes. R may be chosen after the dimension and precision. -/
theorem paper_lower {α : ℝ} (hα : α < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ (s : ℝ),
      (n:ℝ)^(-α) ≤ s → s < 1 → ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] {D : BinaryReduction.WholeWindow.InputClass} {R : ℕ} {Q : ℝ},
      FirstReadAlgorithm (n:=n) μ D .value s R Q → c*(n/s^2) ≤ Q := by
  obtain ⟨c,hc,h⟩ := core.{u} hα
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with n b
  intro inst s hs hs1 Ω m μ p D R Q run
  exact b s hs hs1 μ (fromPaper run)

#print axioms halting
#print axioms core
#print axioms value_lower
#print axioms paper_lower
end
end Matched

