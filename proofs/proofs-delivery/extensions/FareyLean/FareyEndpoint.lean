import GapRationalProtocol

/-! Fixed-coefficient strict-budget upper bound at every allowed denominator cap.
The probability and oracle guarantees below are those of the original binary
matrix query model, including a deterministic cap on every tape. -/
namespace Paper01.FareyEndpoint
open Filter MeasureTheory Adaptive PathCollision ValueQueryModel
open BinaryReduction.WholeWindow GapRationalProtocol GapRationalReadout
noncomputable section

private theorem cost_at_scale {n x y C d : ℝ} (hn : 0 ≤ n) (hx : 0 ≤ x)
    (hy : 1 ≤ y) (hC : 0 < C) (hCy : 98400 / C ≤ y)
    (hd : d^2 ≤ x / y) :
    98400 * n * x * d^4 ≤ C * n * x^3 := by
  have yp : 0 < y := by linarith
  have dy := (le_div_iff₀ yp).mp hd
  have cy : 98400 ≤ C * y := by
    have := (div_le_iff₀ hC).mp hCy
    linarith
  have d2 : d^2 ≤ x := by
    nlinarith [mul_nonneg (sq_nonneg d) (sub_nonneg.mpr hy)]
  calc
    98400*n*x*d^4 = n*x*((98400*d^2)*d^2) := by ring
    _ ≤ n*x*(((C*y)*d^2)*d^2) := by gcongr
    _ = n*x*(C*(d^2*y)*d^2) := by ring
    _ ≤ n*x*(C*x*x) := by gcongr
    _ = C*n*x^3 := by ring

/-- All denominator caps in the stated range work beyond the same dimension
threshold, for every chosen positive coefficient in the hard query budget. -/
theorem uniform_exact (C : ℝ) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ D : ℕ, 0 < D →
      (D:ℝ)^2 ≤ Real.log n / Real.log (Real.log n) →
      ∃ R Q : ℕ, (∀ [NeZero n], Available n D 0 R Q) ∧
        (R:ℝ) ≤ 8200*(D:ℝ)^2 ∧
        (Q:ℝ) ≤ min ((n:ℝ)^2) (C*n*(Real.log n)^3) := by
  have hx := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hy := Real.tendsto_log_atTop.comp hx
  filter_upwards [GapRationalProtocol.uniform, hx.eventually_ge_atTop 0,
    hy.eventually_ge_atTop 1, hy.eventually_ge_atTop (98400/C)] with n alg xn yn coef
  intro D hD hd
  obtain ⟨R,Q,run,hR,hQ⟩ := alg D hD 0 (le_of_lt (precision_pos hD))
  refine ⟨R,Q,run,hR,hQ.trans (min_le_min_left _ ?_)⟩
  exact cost_at_scale (Nat.cast_nonneg n) xn yn hC coef hd

/-- The zero-width promise and winning event really mean membership and
equality of the decoded value, respectively (with no integrality contract
on approximations). -/
theorem exact_promise_iff {n D : ℕ} [NeZero n] (A : MatrixInput n) :
    Promise n D 0 A ↔ BoundedFraction D (val A) := by
  constructor
  · rintro ⟨v,hv,hs⟩
    have z : val A - v = 0 := by simpa using hs
    rwa [sub_eq_zero.mp z]
  · intro h
    exact ⟨val A,h,by simp⟩

theorem exact_event {x v : ℝ} : |x-v| ≤ (0:ℝ)/2 ↔ x=v := by simp [sub_eq_zero]

#print axioms uniform_exact
#print axioms exact_promise_iff
#print axioms exact_event
end
end Paper01.FareyEndpoint
