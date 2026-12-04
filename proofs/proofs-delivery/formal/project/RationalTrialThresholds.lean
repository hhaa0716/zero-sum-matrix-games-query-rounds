import IntervalSolver

/-! The thresholds passed to the LPs are rational along every branch of the
actual outer interval solver. The target precision only determines when to
stop, so it need not be rational for this property. -/

namespace Paper01.RationalCenters
open Upper.IntervalSolver
variable {I J : Type*} [Fintype I] [Fintype J]

theorem rational_endpoints (trial : ℕ → State I J → Reply I J)
    (x : Mix I) (y : Mix J) (t : ℕ) :
    ∃ l u : ℚ, (run trial x y t).lo = (l:ℝ) ∧ (run trial x y t).hi = (u:ℝ) := by
  induction t with
  | zero => exact ⟨0, 1, by simp [run, initial], by simp [run, initial]⟩
  | succ t ih =>
    obtain ⟨l,u,hl,hu⟩ := ih
    cases h : trial t (run trial x y t) with
    | inl r =>
      refine ⟨(l+u)/2 - (u-l)/8, u, ?_, ?_⟩ <;>
        simp [run, h, update, Upper.IntervalSolver.midpoint, error, width, hl, hu]
    | inr c =>
      refine ⟨l, (l+u)/2 + (u-l)/8, ?_, ?_⟩ <;>
        simp [run, h, update, Upper.IntervalSolver.midpoint, error, width, hl, hu]

/-- The two dense inner tolerances (universal and grouped) and the sparse
clipping threshold are included together with the matrix-game threshold v.
The witnesses hold even for inaccurate trial replies and irrational saved
strategies, since the endpoint update only uses the side of the reply. -/
theorem actual_thresholds (trial : ℕ → State I J → Reply I J) (x : Mix I) (y : Mix J)
    (t H d : ℕ) :
    let b := run trial x y t
    ∃ l u v e δ₀ δ τ : ℚ, b.lo = (l:ℝ) ∧ b.hi = (u:ℝ) ∧
      Upper.IntervalSolver.midpoint b = (v:ℝ) ∧ error b = (e:ℝ) ∧
      error b / 16 = (δ₀:ℝ) ∧ error b / (16*((H:ℝ)+1)) = (δ:ℝ) ∧
      error b / (4*(d:ℝ)) = (τ:ℝ) := by
  dsimp only
  obtain ⟨l,u,hl,hu⟩ := rational_endpoints trial x y t
  let e := (u-l)/8
  refine ⟨l, u, (l+u)/2, e, e/16, e/(16*((H:ℚ)+1)), e/(4*(d:ℚ)), hl, hu, ?_⟩
  simp [Upper.IntervalSolver.midpoint, error, width, hl, hu, e]

#print axioms actual_thresholds
end Paper01.RationalCenters
