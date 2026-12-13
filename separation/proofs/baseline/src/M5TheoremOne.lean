import M5Honest

namespace Review.Manuscript
open Batch2 Real BinaryReduction.FrontTwoBatch Finset Thin
open scoped Classical
noncomputable section
open BinaryReduction.WholeWindow Complexity Filter MeasureTheory
theorem strategies {s0 : ℝ} (h0 : 0<s0) (h1 : s0<1/2) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ D s, 0<s → s≤s0 →
      (∀ t, (t = .gap ∨ t = .both) →
        c*(n*paperF n s) ≤ optimum terminates n D t s ∧
        optimum terminates n D t s ≤ (10:ℝ)^17*(n*paperF n s)) ∧
      ∃ R : ℕ, Exact n D s R ((10:ℝ)^17*(n*paperF n s)) ∧ (R:ℝ) ≤ (10:ℝ)^10/s := by
  obtain ⟨c,hc,y⟩ := full_range h0 h1
  refine ⟨c,hc,?_⟩
  filter_upwards [y] with m a
  intro z D s hs h
  rw [←notation_eq]
  exact ⟨fun t ht => (a terminates sandwich D t ht s hs h).1,
    (a terminates sandwich D .both (Or.inr rfl) s hs h).2⟩

theorem fixed_batches {s : ℝ} (hs : 0<s) (hs' : s<1/2) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ D,
      (∀ t, (t = .gap ∨ t = .both) →
        c*(n*log (log n)) ≤ optimum terminates n D t s ∧
        optimum terminates n D t s ≤ (2*10^17/s^2)*(n*log (log n))) ∧
      ∃ R : ℕ, Exact n D s R ((2*10^17/s^2)*(n*log (log n))) ∧ (R:ℝ) ≤ (10:ℝ)^10/s := by
  obtain ⟨c,hc,y⟩ := full_range hs hs'
  have logs : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨c,hc,?_⟩
  filter_upwards [y,logs.eventually (eventually_ge_atTop (4/s^2))] with m a lg
  intro z D
  obtain ⟨l,u⟩ := fixed_compare hs (by linarith) (Nat.cast_pos.mpr (NeZero.pos m)) lg
  have bound : (10:ℝ)^17 * RangeProof.F m s ≤ (2*10^17/s^2)*(m*log (log m)) :=
    (mul_le_mul_of_nonneg_left u (by positivity : (0:ℝ) ≤ 10^17)).trans_eq (by ring)
  obtain ⟨_,r,alg,cap⟩ := a terminates sandwich D .both (Or.inr rfl) s hs le_rfl
  refine ⟨fun t ht => ?_,r,alg.more bound,cap⟩
  have e := (a terminates sandwich D t ht s hs le_rfl).1
  exact ⟨(mul_le_mul_of_nonneg_left l hc.le).trans e.1,e.2.trans bound⟩


def Q (n : ℕ) (D : InputClass) (t : BinaryReduction.WholeWindow.Task) (s : ℝ) :=
  optimum terminates n D t s

/-- All parameters in the paper statement are external. No algorithmic,
screening, minimax, or reduction witness is an input to the result. -/
theorem theoremOne {s0 α : ℝ} (h0 : 0<s0) (h1 : s0<1/2) (ha : α<1/2) :
    (∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ D s, 0<s → s≤s0 →
      (∀ t, (t = .gap ∨ t = .both) →
        c*(n*paperF n s) ≤ Q n D t s ∧ Q n D t s ≤ (10:ℝ)^17*(n*paperF n s)) ∧
      ∃ R : ℕ, Exact n D s R ((10:ℝ)^17*(n*paperF n s)) ∧ (R:ℝ) ≤ (10:ℝ)^10/s) ∧
    (∀ {K H : ℕ} (hk : 0 < K), K=2*H → 1/(K:ℝ)+s0 < 1/2 →
      ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ h : K≤n, ∀ s : ℝ, 0<s → s≤s0 →
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {q : ℝ},
      Edge2.Advice.Almost (Edge2.Advice.Promised (Edge2.Advice.standard hk h)) μ s q →
      c*(n*paperF n s) ≤ q) ∧
    (∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ D s, (n:ℝ)^(-α) ≤ s → s<1 →
      c*(n/s^2) ≤ Q n D .value s ∧ Q n D .value s ≤ 3000003*(n/s^2)) ∧
    (∀ s : ℝ, 0<s → s<1 → ∀ D,
      (∀ n : ℕ, ∀ [NeZero n], (n:ℝ)/3 ≤ Q n D .value s ∧
        Q n D .value s ≤ 3000003*min ((n:ℝ)^2) (n/s^2)) ∧
      ∀ t, (t = .gap ∨ t = .both) →
        Tendsto (fun n => Q n D t s / Q n D .value s) atTop atTop) ∧
    (∀ s : ℝ, 0<s → s<1/2 →
       ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ D,
       (∀ t, (t = .gap ∨ t = .both) →
         c*(n*log (log n)) ≤ Q n D t s ∧
         Q n D t s ≤ (2*10^17/s^2)*(n*log (log n))) ∧
       ∃ R : ℕ, Exact n D s R ((2*10^17/s^2)*(n*log (log n))) ∧ (R:ℝ) ≤ (10:ℝ)^10/s) := by
  refine ⟨strategies h0 h1,?_,?_,?_,fun _ hs h => fixed_batches hs h⟩
  · intro K H hk he hu
    obtain ⟨c,hc,r⟩ := public_ae.{0} hk he h0 hu
    refine ⟨c,hc,?_⟩
    filter_upwards [r] with n e
    intro h s hs ht Ω me μ prob q y
    rw [←notation_eq]
    exact e h s hs ht μ y
  · obtain ⟨c,hc,r⟩ := value_rate ha
    refine ⟨c,hc,?_⟩
    filter_upwards [r] with n e
    exact e terminates sandwich
  intro s hs ht D
  exact ⟨fun n _ => Complexity.estimate sandwich hs ht D n,fun _ g =>
    Edge2.Coarse.Stair.ratio s hs ht sandwich sandwich D D g⟩


#print axioms theoremOne
#print axioms strategies
#print axioms fixed_batches
end
end Review.Manuscript

