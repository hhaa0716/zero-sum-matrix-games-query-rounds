import Endpoint14.SquareAdmissible

/-! Appendix I.14: the quantifiers of the three-entry lower bound on
square binary boards, with a common public density interval and repeat-
aware expected purchases. -/
namespace Endpoint14.PaperEndpoint

open Filter ParameterBridge PaperParameters SquareAdmissible

/-- The public parameters and both endpoints of the density interval
are chosen before quantifying over randomized algorithms. The tape's
type may live in any fixed universe. -/
def HardAt.{u} (n : ℕ) (C x y η : ℝ) : Prop :=
  ∃ (T : ℕ) (rr cc : Fin (n/2)) (rowPhase colPhase : Fin n → Bool) (lo hi : ℚ),
    x*Real.sqrt (η/y)/4096 ≤ (T:ℝ) ∧
    ((hi-lo : ℚ):ℝ) ≤ (1+η)/x ∧
    LowerFor.{u} n C x T (Allowed rr cc rowPhase colPhase lo hi)

/-- Every sufficiently large dimension works, uniformly over the full
range of the density parameter. Matrix order need not be even. -/
theorem three_entry_lower.{u} (C : ℝ) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ η : ℝ, 1/logLogSize n ≤ η → η ≤ 1 →
      HardAt.{u} n C (logSize n) (logLogSize n) η := by
  filter_upwards [paper_parameters C hC] with n ready
  intro η hmin hmax
  have ok := ready η hmin hmax
  obtain ⟨rr,cc,rp,cp,lo,hi,width,lower⟩ := finite_hard.{u} ok
  exact ⟨_,rr,cc,rp,cp,lo,hi,ok.timeLower,width,lower⟩

/-- Explicit threshold version: N may depend on C; it precedes both n
and η in the statement. -/
theorem three_entry_lower_uniform.{u} (C : ℝ) (hC : 0 < C) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ η : ℝ, 1/logLogSize n ≤ η → η ≤ 1 →
      HardAt.{u} n C (logSize n) (logLogSize n) η :=
  Filter.eventually_atTop.mp (three_entry_lower.{u} C hC)

end Endpoint14.PaperEndpoint
