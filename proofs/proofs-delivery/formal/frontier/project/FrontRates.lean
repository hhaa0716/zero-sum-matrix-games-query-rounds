import FrontMain
import FrontGeneral
import FrontCritical
import FrontFeasible

/-! Work--batch lower bounds for the original value and joint-output tasks. -/
namespace Paper01.FrontRates
open BinaryReduction.WholeWindow MeasureTheory
universe u

/-- The serial hidden-block estimate with no construction-specific
hypotheses on the unknown input or private probability law. -/
theorem uniform_lower (t : Task) (usesValue : t = .value ∨ t = .both)
    (a s : ℝ) (hs : 0 < s) (bound : max a s ≤ 1/8) (R : ℕ)
    (run : Feasible.{u} t a s R) : 1/(12*Real.sqrt (s*max a s)) < (R:ℝ) := by
  obtain ⟨Ω, spaces, μ, hp, q, budget, family⟩ := run
  let := spaces
  let := hp
  exact FrontGeneral.batch_lower hs bound R (fun h L hh hL ha hgap =>
    FrontMain.step h L hh hL a s ha hgap t usesValue R q budget μ family)

/-- At exponent surplus 1/k, accuracy 1/k² requires order k^(3/2) batches. -/
theorem critical (t : Task) (usesValue : t = .value ∨ t = .both)
    (k : ℕ) (hk : 8 ≤ k) (R : ℕ)
    (run : Feasible.{u} t (1/(k:ℝ)) (1/(k:ℝ)^2) R) :
    (k:ℝ)*Real.sqrt k/12 < (R:ℝ) := by
  obtain ⟨Ω, spaces, μ, hp, q, budget, family⟩ := run
  let := spaces
  let := hp
  exact FrontGeneral.critical_all k hk R (fun h L hh hL ha hgap =>
    FrontMain.step h L hh hL _ _ ha hgap t usesValue R q budget μ family)

/-- Even if the algorithm, tape and budget can be reselected for every k,
no absolute constant supplies a linear-in-k cap. -/
theorem no_uniform_linear (t : Task) (usesValue : t = .value ∨ t = .both) :
    ¬ ∃ C : ℝ, ∀ k : ℕ, 8 ≤ k → ∃ R : ℕ,
      (R:ℝ) ≤ C*k ∧ Feasible.{u} t (1/(k:ℝ)) (1/(k:ℝ)^2) R := by
  rintro ⟨C, advertised⟩
  obtain ⟨k,hk,hkC⟩ := FrontCritical.defeats_linear C
  obtain ⟨R, cap, run⟩ := advertised k (by omega)
  obtain ⟨Ω, spaces, μ, hp, q, budget, family⟩ := run
  let := spaces
  let := hp
  obtain ⟨hh,hL,ha,hgap,_⟩ := FrontCritical.parameters k hk
  push_cast at hgap
  have b := FrontMain.step _ _ hh hL _ _ ha hgap t usesValue R q budget μ family
  have strict : (↑(FrontCritical.blocks k * FrontCritical.layers k) : ℝ) < R := by exact_mod_cast b
  exact (not_lt_of_ge cap) (hkC.trans strict)

end Paper01.FrontRates
