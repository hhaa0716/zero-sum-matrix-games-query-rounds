import FrontSingleLayer
import FrontMainAll
import FrontFeasible

/-! The hidden-word family with one-letter words covers every strictly
subquadratic exponent. Its constants are uniform up to but excluding one. -/
namespace Paper01.FrontLargePremium
open BinaryReduction.WholeWindow
universe u

theorem small_rounds (t : Task) {a s : ℝ} (ha : a<1) (hs : 0<s) (hs8 : s≤1/8)
    (R : ℕ) (run : FrontRates.Feasible.{u} t a s R) :
    1/(8*Real.sqrt s) < (R:ℝ) := by
  obtain ⟨h,hh,prec,bound⟩ := FrontSingleLayer.parameters hs hs8
  obtain ⟨Ω,spaces,μ,hp,q,budget,family⟩ := run
  let := spaces
  let := hp
  have hR := FrontMain.step_all_pos h 1 hh (by decide) a s (by simpa using ha)
    (by simpa using prec) t R q budget μ family
  have lower : (h:ℝ) < R := by exact_mod_cast (show h < R by simpa using hR)
  exact bound.trans_lt lower

theorem lower (t : Task) {a s : ℝ} (ha : 1/8≤a) (ha1 : a<1) (hs : 0<s) (hs8 : s≤1/8)
    (R : ℕ) (run : FrontRates.Feasible.{u} t a s R) :
    1/(24*Real.sqrt (s*max a s)) < (R:ℝ) :=
  (FrontSingleLayer.comparison ha hs).trans_lt (small_rounds t ha1 hs hs8 R run)

#print axioms lower
end Paper01.FrontLargePremium
