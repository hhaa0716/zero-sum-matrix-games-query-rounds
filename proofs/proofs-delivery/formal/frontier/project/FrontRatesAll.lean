import FrontRates
import FrontMainAll

/-! Uniform work--batch lower bounds, including strategy search alone. -/
namespace Paper01.FrontRates
open BinaryReduction.WholeWindow MeasureTheory
universe u

private theorem block_strict (t : Task) {a s : ℝ} {R : ℕ}
    (run : Feasible.{u} t a s R) (h L : ℕ) (hh : 0<h) (hL : 2≤L)
    (exponent : a<1/(L:ℝ)) (precision : s<1/(2*(h:ℝ)*((h:ℝ)*L+1))) : h*L<R := by
  obtain ⟨Ω, spaces, μ, hp, q, budget, family⟩ := run
  let := spaces
  let := hp
  exact FrontMain.step_all h L hh hL a s exponent precision t R q budget μ family

/-- The fixed-exponent budget ranges over all admissible private laws. -/
theorem uniform_lower_all (t : Task) (a s : ℝ) (hs : 0<s)
    (bound : max a s ≤ 1/8) (R : ℕ) (run : Feasible.{u} t a s R) :
    1/(12*Real.sqrt (s*max a s)) < (R:ℝ) :=
  FrontGeneral.batch_lower hs bound R (block_strict t run)

theorem critical_all (t : Task) (k : ℕ) (hk : 8≤k) (R : ℕ)
    (run : Feasible.{u} t (1/(k:ℝ)) (1/(k:ℝ)^2) R) :
    (k:ℝ)*Real.sqrt k/12 < (R:ℝ) :=
  FrontGeneral.critical_all k hk R (block_strict t run)

theorem no_uniform_linear_all (t : Task) :
    ¬ ∃ C : ℝ, ∀ k : ℕ, 8 ≤ k → ∃ R : ℕ,
      (R:ℝ) ≤ C*k ∧ Feasible.{u} t (1/(k:ℝ)) (1/(k:ℝ)^2) R := by
  rintro ⟨C, advertised⟩
  obtain ⟨k,hk,hkC⟩ := FrontCritical.defeats_linear C
  obtain ⟨R, cap, run⟩ := advertised k (by omega)
  obtain ⟨hh,hL,ha,hgap,_⟩ := FrontCritical.parameters k hk
  push_cast at hgap
  have b := block_strict t run _ _ hh hL ha hgap
  have strict : (↑(FrontCritical.blocks k * FrontCritical.layers k) : ℝ) < R := by exact_mod_cast b
  exact (not_lt_of_ge cap) (hkC.trans strict)

end Paper01.FrontRates
