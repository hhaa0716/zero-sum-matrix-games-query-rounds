import FrontBitRates
import FrontSquareRoot
import FrontInverseMain

/-! Work exponents for a square-root batch deadline when input entries
are bits. A different dimension-uniform algorithm may be chosen at each
accuracy. The success and expected cost conventions are those of the paper. -/
namespace Paper01.FrontBitDeadline
open BinaryReduction.WholeWindow Filter
open scoped Topology
universe u

def SquareRootPossible (t : Task) (a : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0<C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ R : ℕ,
    (R:ℝ) ≤ C/Real.sqrt s ∧ FrontBitRateCore.Feasible.{u} t (a s) s R

/-- A positive, explicit surplus above linear work is necessary on
binary boards even for either of the component tasks on its own. -/
theorem exponent_floor (t : Task) {a s C : ℝ} (hs : 0<s) (hC : 0<C)
    (fine : s<1/(144*C^2)) (range : max a s ≤ 1/8) (R : ℕ)
    (run : FrontBitRateCore.Feasible.{u} t a s R) (speed : (R:ℝ)≤C/Real.sqrt s) :
    1/(144*C^2)<a :=
  FrontInverse.necessary_strict hs hC fine
    (FrontBitRates.uniform_lower_all t a s hs range R run) speed

theorem positive_surplus (t : Task) (a : ℝ → ℝ)
    (possible : SquareRootPossible.{u} t a) :
    ∃ d : ℝ, 0<d ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), d ≤ a s := by
  obtain ⟨C,hC,protocols⟩ := possible
  let d : ℝ := min (1/8) (1/(144*C^2))
  have hd : 0<d := lt_min (by norm_num) (by positivity)
  have d8 : d ≤ 1/8 := min_le_left ..
  have dC : d ≤ 1/(144*C^2) := min_le_right ..
  refine ⟨d,hd,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hd,protocols] with s hs run
  obtain ⟨R,speed,good⟩ := run
  by_cases large : 1/8 ≤ a s
  · exact d8.trans large
  · exact dC.trans (exponent_floor t hs.1 hC (hs.2.trans_le dC)
      (max_le (le_of_not_ge large) (hs.2.le.trans d8)) R good speed).le

/-- Binary and rational input classes have the same qualitative threshold
for every accuracy-dependent allowance, including oscillatory ones. -/
theorem square_root_iff (t : Task) (a : ℝ → ℝ) :
    SquareRootPossible.{0} t a ↔ ∃ d : ℝ, 0<d ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), d ≤ a s := by
  refine ⟨positive_surplus t a,?_⟩
  intro positive
  obtain ⟨C,hC,rational⟩ := (FrontRates.square_root_iff t a).mpr positive
  refine ⟨C,hC,?_⟩
  filter_upwards [rational] with s h
  obtain ⟨R,speed,run⟩ := h
  exact ⟨R,speed,FrontBitRateCore.restrict run⟩

def Meets (t : Task) (K s a : ℝ) : Prop :=
  ∃ R : ℕ, FrontBitRateCore.Feasible.{0} t a s R ∧ (R:ℝ) ≤ K/Real.sqrt s

noncomputable def required (t : Task) (K s : ℝ) : ℝ :=
  sInf {a : ℝ | 0≤a ∧ Meets t K s a}

/-- The infimum concerns the exponent slack; the query exponent is one
plus this number. The set of admissible exponents need not contain it. -/
theorem required_bounds (t : Task) {K s : ℝ} (hK : 2200≤K) (hs : 0<s)
    (fine : s<1/(144*K^2)) :
    1/(144*K^2) ≤ required t K s ∧ required t K s ≤ 774^2/K^2 := by
  have unit : 1/(144*K^2) ≤ 1 :=
    (div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg (K-2200)])
  obtain ⟨R,rat,speed⟩ := FrontInverseMain.deadline_sufficient t hK hs (fine.le.trans unit)
  apply FrontInverse.infimum_window hK hs fine (fun a => Meets t K s a) _
    ⟨R,FrontBitRateCore.restrict rat,speed⟩
  intro a _ range ⟨R,run,speed⟩
  exact ⟨R,FrontBitRates.uniform_lower_all t a s hs range R run,speed⟩

#print axioms square_root_iff
#print axioms required_bounds
end Paper01.FrontBitDeadline
