import FrontInverse
import FrontRatesAll
import FrontUpperMain

/-! A work-exponent characterization for the actual rational-matrix query model.
The budget exponent and batch cap are uniform in the matrix dimension, after
choosing the tolerance. The infimum need not be attained. -/
namespace Paper01.FrontInverseMain

open BinaryReduction.WholeWindow FrontRates FrontInverse
noncomputable section

/-- Existence of a protocol within the chosen latency multiplier. -/
def Meets (t : Task) (K s a : ℝ) : Prop :=
  ∃ R : ℕ, Feasible.{0} t a s R ∧ (R:ℝ) ≤ K/Real.sqrt s

def required (t : Task) (K s : ℝ) : ℝ := sInf {a : ℝ | 0≤a ∧ Meets t K s a}

/-- A deadline forces a positive exponent beyond linear querying, for each
of the value, strategy, and joint tasks. -/
theorem deadline_requires (t : Task) {K a s : ℝ} (hK : 0<K) (hs : 0<s)
    (fine : s<1/(144*K^2)) (range : max a s ≤ 1/8) (work : Meets t K s a) :
    1/(144*K^2) < a := by
  obtain ⟨R,run,speed⟩ := work
  exact necessary_strict hs hK fine (uniform_lower_all t a s hs range R run) speed

/-- The explicitly chosen premium uses a single fully compiled protocol for
each dimension and works at every precision in (0,1]. -/
theorem deadline_sufficient (t : Task) {K s : ℝ} (hK : 2200≤K) (hs : 0<s) (hs1 : s≤1) :
    Meets t K s ((774/K)^2) := by
  obtain ⟨positive,small,enough⟩ := large_multiplier hK
  exact ⟨_, FrontUpperMain.feasible t _ s positive (by linarith) hs, enough s hs hs1⟩

/-- Matching order in the latency multiplier, with explicit constants.
The work exponent itself is `1 + required t K s`. -/
theorem required_bounds (t : Task) {K s : ℝ} (hK : 2200≤K) (hs : 0<s)
    (fine : s<1/(144*K^2)) :
    1/(144*K^2) ≤ required t K s ∧ required t K s ≤ 774^2/K^2 := by
  have hk0 : 0<K := by linarith
  have unit : 1/(144*K^2) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg (K-2200)])
  apply infimum_window hK hs fine (fun a => Meets t K s a) _
    (deadline_sufficient t hK hs (fine.le.trans unit))
  intro a _ hsmall work
  obtain ⟨R,run,speed⟩ := work
  exact ⟨R, uniform_lower_all t a s hs hsmall R run, speed⟩

end
end Paper01.FrontInverseMain
