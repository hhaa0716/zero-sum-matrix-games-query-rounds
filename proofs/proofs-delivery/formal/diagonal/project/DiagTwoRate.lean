import FrontTwoRate

/-! A quarter-power large clipping factor leaves room for logarithmic
sampling overhead, even as the target precision depends on dimension.
Retain the original thresholds, and charge 32 per large-scale center path. -/
namespace Paper01.DiagTwoRate
open Finset Real Upper StageBudget DensePotential
open FrontTwoRate hiding find_step centers_step inner
noncomputable section

def inner (a e : ℝ) : ℕ := ⌈321 / FrontTwoRate.scale a e⌉₊

theorem find_step {a e : ℝ} (ha : 0 < a) (he : 0 < e)
    (rS cS rL cL : ℕ → ℝ)
    (hpos : ∀ i < inner a e, 0 ≤ rS i ∧ 0 ≤ cS i ∧ 0 ≤ rL i ∧ 0 ≤ cL i)
    (brS : ∑ i ∈ range (inner a e), rS i ≤ 8/a)
    (bcS : ∑ i ∈ range (inner a e), cS i ≤ 8/a)
    (brL : ∑ i ∈ range (inner a e), rL i ≤ 32)
    (bcL : ∑ i ∈ range (inner a e), cL i ≤ 32) :
    ∃ i < inner a e, rS i ≤ small a e ∧ cS i ≤ small a e ∧
      rL i ≤ large a e ∧ cL i ≤ large a e := by
  have hx : 0 < scale a e := Real.sqrt_pos.mpr (mul_pos ha he)
  let charge i := a*(rS i+cS i) + (rL i+cL i)
  have total : ∑ i ∈ range (inner a e), charge i ≤ 80 := by
    simp only [charge, sum_add_distrib, ← mul_sum]
    linarith [(le_div_iff₀ ha).mp brS, (le_div_iff₀ ha).mp bcS]
  by_contra! failure
  have each (i : ℕ) (hi : i < inner a e) : scale a e / 4 ≤ charge i := by
    obtain ⟨rs,cs,rl,cl⟩ := hpos i hi
    have s (z : ℝ) (h : ¬ z ≤ small a e) : scale a e < (a*z)*4 := by
      have hz : scale a e/(4*a) < z := lt_of_not_ge h
      linarith only [(div_lt_iff₀ (show 0<4*a by positivity)).mp hz]
    by_cases h₁ : rS i ≤ small a e
    · by_cases h₂ : cS i ≤ small a e
      · by_cases h₃ : rL i ≤ large a e
        · have hh := failure i hi h₁ h₂ h₃
          change scale a e/4 < cL i at hh
          dsimp [charge]; nlinarith [mul_nonneg ha.le (add_nonneg rs cs)]
        · have hh : scale a e/4 < rL i := lt_of_not_ge h₃
          dsimp [charge]; nlinarith [mul_nonneg ha.le (add_nonneg rs cs)]
      · dsimp [charge]; nlinarith [s _ h₂, mul_nonneg ha.le rs]
    · dsimp [charge]; nlinarith [s _ h₁, mul_nonneg ha.le cs]
  have lower := sum_le_sum (s := range (inner a e)) (fun i hi => each i (mem_range.mp hi))
  simp only [sum_const, card_range, nsmul_eq_mul] at lower
  have round : 321 ≤ (inner a e : ℝ)*scale a e := (div_le_iff₀ hx).mp (Nat.le_ceil _)
  linarith

theorem centers_step {I J : Type*} {a e : ℝ} (ha : 0 < a) (he : 0 < e) {n : ℕ} (hn : 1 ≤ n)
    (A : I → Fin n → ℝ) (C : J → Fin n → ℝ) (v w : ℝ) (B : ℕ → Finset I) (D : ℕ → Finset J)
    (p q : ℕ → Fin n → ℝ) (hp : Centers A v (inner a e) B p) (hq : Centers C w (inner a e) D q) :
    ∃ i < inner a e, excess p a i ≤ small a e ∧ excess q a i ≤ small a e ∧
      excess p (1/4) i ≤ large a e ∧ excess q (1/4) i ≤ large a e := by
  apply find_step ha he _ _ _ _ (fun i _ =>
    ⟨excess_nonneg .., excess_nonneg .., excess_nonneg .., excess_nonneg ..⟩)
  · exact actual_centers_charge hn A B v a ha p hp.1 hp.2
  · exact actual_centers_charge hn C D w a ha q hq.1 hq.2
  · convert actual_centers_charge hn A B v (1/4) (by norm_num) p hp.1 hp.2 using 1 <;> norm_num [excess]
  · convert actual_centers_charge hn C D w (1/4) (by norm_num) q hq.1 hq.2 using 1 <;> norm_num [excess]


end
end Paper01.DiagTwoRate
