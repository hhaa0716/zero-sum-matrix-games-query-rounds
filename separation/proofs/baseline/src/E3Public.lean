import E3Merge
import Edge2AdviceSmall

namespace RangeProof
open Edge2.Advice Real Filter MeasureTheory
noncomputable section
universe u

theorem given_value {K H : ℕ} {s0 : ℝ} (hk : 0 < K) (he : K=2*H)
    (hs0 : 0<s0) (hu : 1/(K:ℝ)+s0 < 1/2) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ h : K≤n, ∀ s : ℝ, 0<s → s≤s0 →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {Q : ℝ},
      Solver (standard hk h) μ s Q → c*F n s ≤ Q := by
  apply merge hk he hs0 hu
  intro n N h hn hN x a ha ha' hx num Ω m μ p q alg
  exact Edge2.Advice.small hk h he hn hN ha ha' hx num alg

theorem public_lower {s0 : ℝ} (hs0 : 0<s0) (h : s0<1/2) :
    ∃ K : ℕ, ∃ hk : 0 < K, 1/(K:ℝ)+s0<1/2 ∧
      ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ h : K≤n, ∀ s : ℝ, 0<s → s≤s0 →
        ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {Q : ℝ},
        Solver (standard hk h) μ s Q → c*F n s ≤ Q := by
  obtain ⟨H,hH⟩ := exists_nat_gt (1/(1/2-s0))
  have p : 0 < 1/2-s0 := by linarith
  have q : (0:ℝ) < H := lt_trans (by positivity) hH
  have hK : 0 < 2*H := Nat.mul_pos (by decide) (by exact_mod_cast q)
  have hu : 1/((2*H:ℕ):ℝ)+s0<1/2 := by
    push_cast
    rw [← lt_sub_iff_add_lt,div_lt_iff₀ (by positivity : 0 < 2*(H:ℝ))]
    linarith [(div_lt_iff₀ p).mp hH]
  exact ⟨2*H,hK,hu,given_value hK rfl hs0 hu⟩

#print axioms given_value
#print axioms public_lower
end
end RangeProof

