import R5Every
import R5EvenLower

namespace PublicRounds
open Edge2 hiding mean avg
open Edge2.Advice Finset Real MeasureTheory Paper01 Paper01.Adaptive Paper01.PathCollision
open Paper01.ValueQueryModel Paper01.FirstReadNormalForm Paper01.Upper.IntervalSolver
open Paper01.FrontBitPay
open scoped Classical
noncomputable section
variable {n N h l m L d K R : ℕ} {s q a : ℝ}
open Filter
universe u


/-- The promised theorem holds simultaneously for every intermediate
model. In particular it holds with an expected budget and all decision
events measurable. K is fixed before the exponent, precision, public
partition or algorithm is chosen. -/
theorem theoremA_balanced {s₀ : ℝ} (_hs₀ : 0<s₀) (hs₁ : s₀<1/2) :
    ∃ K, IsLeast {K | eligible s₀ K} K ∧
    ∀ (F : Partition K), Balanced F →
    ∀ a s : ℝ, 0≤a → a<1 → 0<s → s ≤ s₀ →
    ∀ P : ℕ → Prop, (∀ R, Every F a s R → P R) → (∀ R, P R → Loose.{0} F a s R) →
      let b := Unified.opt P
      IsLeast {R | P R} b ∧ 1/(24*K*√(s*max a s)) < (b:ℝ) ∧
      (b:ℝ) ≤ 2322/√(s*max a s) ∧
      ∃ R, Every F a s R ∧ (R:ℝ) ≤ 2322/√(s*max a s) := by
  obtain ⟨K,least⟩ := choose_even hs₁
  obtain ⟨hK,ev,hu⟩ := least.1
  have hK2 : 2 ≤ K := by
    by_contra! e
    have u : K=1 := by omega
    rw [u,Nat.cast_one,div_one] at hu
    linarith
  refine ⟨K,least,?_⟩
  intro F good a s ha ha1 hs hs0 P upper lower
  obtain ⟨R,b,run⟩ := Unified.curveUpper .binary .gap ha ha1 hs (by linarith)
  have all := ignore_every F hK run
  obtain ⟨l,u⟩ := Unified.attain (M:=P) (upper R all)
  exact ⟨l,all_public_lower (hK:=hK) good hK2 hu ha1 hs hs0 (lower _ l.1),
    (Nat.cast_le.mpr u).trans b,R,all,b⟩

#print axioms theoremA_balanced
#print axioms all_public_lower
#print axioms Every.forget

end
end PublicRounds

