import FrontTwoBatch
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! Finite query accounting for the localized grid of two-scale trials. -/
namespace Paper01.DiagProduct
open Filter
noncomputable section

/-- The large rectangle has room to absorb five logarithmic factors. -/
theorem log_absorb : ∀ᶠ n : ℕ in atTop, (Real.log n)^5 ≤ Real.sqrt n := by
  have h := (isLittleO_log_rpow_rpow_atTop (5 : ℝ)
    (show (0 : ℝ) < 1/2 by norm_num)).comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.def (show (0 : ℝ) < 1 by norm_num)] with n hn
  have h5 (z : ℝ) : z ^ (5 : ℝ) = z ^ (5 : ℕ) := by norm_num
  have h' : |(Real.log n)^5| ≤ |Real.sqrt n| := by
    simpa only [Function.comp_apply, h5, Real.norm_eq_abs,
      one_mul, ← Real.sqrt_eq_rpow] using hn
  exact (le_abs_self _).trans (h'.trans_eq (abs_of_nonneg (Real.sqrt_nonneg _)))

/-- Total paid entries in the fine stage, including both full-line scans
and the large-large rectangle. The expression is the compiled algorithm's
budget, including its saturation at the number of matrix cells. -/
theorem cost {n g d l k T : ℕ} {x C : ℝ}
    (hn : 1 ≤ (n : ℝ)) (hx : 1 ≤ x) (hC : 1 ≤ C)
    (hlog : x^5 ≤ Real.sqrt n)
    (hT : (T : ℝ) ≤ C*x) (hg : (g : ℝ) ≤ C*Real.sqrt x)
    (hd : (d : ℝ) ≤ C*x^(1/4 : ℝ)*x^5)
    (hl : (l : ℝ) ≤ C*(n : ℝ)^(1/4 : ℝ)*x^5)
    (hk : (k : ℝ) ≤ C*x^3) :
    (BinaryReduction.FrontTwoBatch.budget n g d l k T : ℝ) ≤ 5*C^4*n*x^7 := by
  have hx0 : 0 ≤ x := by linarith
  have hc0 : 0 ≤ C := by linarith
  have hnp : 0 < (n : ℝ) := by linarith
  have sx1 : 1 ≤ Real.sqrt x := (Real.one_le_sqrt).mpr hx
  have sx : Real.sqrt x ≤ x := by
    nlinarith [Real.sq_sqrt hx0, mul_nonneg (sub_nonneg.mpr sx1) (Real.sqrt_nonneg x)]
  have hf : x^(1/4 : ℝ) ≤ Real.sqrt x := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have ds : (d : ℝ) ≤ C*Real.sqrt x*x^5 := by
    exact hd.trans (by gcongr)
  have ks : (k : ℝ) ≤ C*Real.sqrt x*x^5 := by
    obtain h₃ := pow_le_pow_right₀ hx (show 3 ≤ 5 by decide)
    calc
      _ ≤ C*x^3 := hk
      _ ≤ C*x^5 := by gcongr
      _ ≤ C*Real.sqrt x*x^5 := by
        have := mul_le_mul_of_nonneg_left sx1 hc0
        gcongr
        linarith
  have hnquarter : ((n : ℝ)^(1/4 : ℝ))^2 = Real.sqrt n := by
    rw [sq, ← Real.rpow_add hnp, Real.sqrt_eq_rpow]
    norm_num
  have ls : (l : ℝ)*(l : ℝ) ≤ C^2*n*x^5 := by
    calc
      _ ≤ (C*(n : ℝ)^(1/4 : ℝ)*x^5)^2 := by
        rw [sq]
        exact mul_self_le_mul_self (by positivity) hl
      _ = C^2*(((n : ℝ)^(1/4 : ℝ))^2)*x^5*x^5 := by ring
      _ = C^2*Real.sqrt n*x^5*x^5 := by rw [hnquarter]
      _ ≤ C^2*Real.sqrt n*Real.sqrt n*x^5 := by gcongr
      _ = C^2*n*x^5 := by
        nlinarith only [congrArg (fun v : ℝ => C^2*v*x^5)
          (Real.sq_sqrt (show 0 ≤ (n : ℝ) by positivity))]
  have linear : (T : ℝ)*g*((n : ℝ)*(C*Real.sqrt x*x^5)) ≤ C^3*n*x^7 := by
    calc
      _ ≤ (C*x)*(C*Real.sqrt x)*(n*(C*Real.sqrt x*x^5)) := by gcongr
      _ = C^3*n*x^6*(Real.sqrt x)^2 := by ring
      _ = C^3*n*x^7 := by rw [Real.sq_sqrt hx0]; ring
  have rect : (T : ℝ)*g*(C^2*n*x^5) ≤ C^4*n*x^7 := by
    have hg' := hg.trans (mul_le_mul_of_nonneg_left sx hc0)
    calc
      _ ≤ (C*x)*(C*x)*(C^2*n*x^5) := by gcongr
      _ = C^4*n*x^7 := by ring
  have hcub := pow_le_pow_right₀ hC (show 3 ≤ 4 by decide)
  have c₃ : C^3*n*x^7 ≤ C^4*n*x^7 := by gcongr
  have raw : (T : ℝ)*g*(2*n*d+l*l+2*n*k) ≤
      (T : ℝ)*g*(2*n*(C*Real.sqrt x*x^5) + C^2*n*x^5 + 2*n*(C*Real.sqrt x*x^5)) := by
    gcongr
  have capNat : BinaryReduction.FrontTwoBatch.budget n g d l k T ≤
      T*g*(2*n*d+l*l+2*n*k) := min_le_right _ _
  have cap : (BinaryReduction.FrontTwoBatch.budget n g d l k T : ℝ) ≤
      (T : ℝ)*g*(2*n*d+l*l+2*n*k) := by exact_mod_cast capNat
  apply cap.trans
  apply raw.trans
  linarith only [show (T : ℝ)*g*(2*n*(C*Real.sqrt x*x^5) + C^2*n*x^5 + 2*n*(C*Real.sqrt x*x^5)) =
      4*((T : ℝ)*g*(n*(C*Real.sqrt x*x^5))) + (T : ℝ)*g*(C^2*n*x^5) by ring,
    linear, rect, c₃]

end
end Paper01.DiagProduct
