import V2Converse
namespace Matched
open Finset Real Paper01.FirstReadNormalForm MeasureTheory
noncomputable section

variable {n N R : ℕ} [NeZero n] {s Q : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Finite sample converse. No premise about a distribution or decision tree. -/
theorem fine {B δ : ℝ} (hB : 0 < B)
    (priors : ∀ (m : ℕ) (x : ℝ), 1 ≤ log m → 0 < x →
      Nonempty (Pair ⌈40*log m⌉₊ x B (1 / (m:ℝ)^δ)))
    (hn : 10 ≤ (n:ℝ)) (hl : 1 ≤ log n) (hs : 0 < s) (hs1 : s ≤ 1/2)
    (hr : 2*B*s ≤ 1/8)
    (wide : 1280000*B^2*log n ≤ n*s^2)
    (marks : 100*log n < n*s^2)
    (rows : 48*log n ≤ (n:ℝ)*(1/(n:ℝ)^δ)*s^2)
    (alg : Estimator n μ s Q) :
    (1/(20*10^9*B^4)) * (n/s^2) ≤ Q := by
  have hn0 : 0 < (n:ℝ) := by linarith
  have hn1 : 1 ≤ (n:ℝ) := by linarith
  have hl0 : 0 < log n := by linarith
  obtain ⟨P⟩ := priors n s hl hs
  let θ := 100*log n / (n*s^2)
  let N := ⌊(n:ℝ)/(10^9*B^4*s^2)⌋₊
  have hθ : 0 < θ := by unfold θ; positivity
  have hθ1 : θ < 1 := (div_lt_one (by positivity : 0 < (n:ℝ)*s^2)).mpr marks
  have hcol : 48*log n ≤ (n:ℝ)*θ*s^2 := by
    have he : (n:ℝ)*θ*s^2 = 100*log n := by unfold θ;field_simp
    linarith
  have weak := (weakProb P hs (by linarith) (by linarith) hθ hθ1 (n:=n)).trans
    (smallTail hn1 hcol)
  have strong := (strongProb (n:=n) P hs hs1 θ).trans (smallTail hn1 rows)
  have close (t : DT n) (ht : Ok ∅ N t) :
      |(lawOnBoards n P P.weak θ).E (eval t) - (lawOnBoards n P P.strong θ).E (eval t)| ≤
        4/(n:ℝ)^3 := by
    rw [onBoards,onBoards]
    exact indistinguishable P ht hs hB hn1 (Nat.le_ceil _) hr hθ hθ1 rfl
      (Nat.floor_le (by positivity)) wide
  have h := converse _ _ hs weak strong close alg
  have e : 1/(n:ℝ)^2 ≤ 1/100 := (one_div_le_one_div_of_le (by norm_num)
    (show (100:ℝ) ≤ (n:ℝ)^2 by nlinarith))
  have b : 4/(n:ℝ)^3 ≤ 1/100 := by
    apply (div_le_iff₀ (by positivity : 0 < (n:ℝ)^3)).mpr
    have hn3 := pow_le_pow_left₀ (show (0:ℝ) ≤ 10 by norm_num) hn 3
    linarith
  have hq : (1:ℝ)/10 ≤ price N * Q := by linarith
  unfold price at hq
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hq
  have hfloor : (n:ℝ)/(10^9*B^4*s^2) < (N:ℝ)+1 := Nat.lt_floor_add_one _
  calc
    _ = ((n:ℝ)/(10^9*B^4*s^2))/20 := by field_simp
    _ ≤ _ := by linarith

#print axioms fine
end
end Matched

