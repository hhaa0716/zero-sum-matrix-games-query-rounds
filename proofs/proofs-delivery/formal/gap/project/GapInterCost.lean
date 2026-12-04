import GapInterDefs
import DiagActualDraws
import DiagProduct
import CrossAsymptotic
import Mathlib.Tactic

namespace Paper01.GapInterCost
open Filter BinaryReduction
noncomputable section

private theorem finiteRate {n : ℕ} {C : ℝ} (hn : 4 ≤ n) (hC : 1400 ≤ C)
    (h : DiagParameter.Bounds n) (hlog : (DiagParams.L n)^5 ≤ Real.sqrt n)
    (hd : (DiagParams.d n:ℝ) ≤ C*(DiagParams.L n)^(1/4:ℝ)*(DiagParams.L n)^5)
    (hl : (DiagParams.l n:ℝ) ≤ C*(n:ℝ)^(1/4:ℝ)*(DiagParams.L n)^5)
    (hk : (DiagParams.k n:ℝ) ≤ C*(DiagParams.L n)^3) :
    (paid n : ℝ) ≤ (120000 + 20*C^3)*n*(DiagParams.L n)^(13/2:ℝ) ∧
    (rounds n : ℝ) ≤ 2814*(DiagParams.L n / Real.sqrt (Real.log (DiagParams.L n))) := by
  let x := DiagParams.L n
  let z := x^(1/4 : ℝ)
  have hx : 1 ≤ x := h.large
  have hx0 : 0 < x := by linarith
  have hz : 1 ≤ z := Real.one_le_rpow hx (by norm_num)
  have hz0 : 0 < z := by linarith
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hC1 : 1 ≤ C := by linarith
  have hC0 : 0 ≤ C := by linarith
  have z4 : z^4 = x := by
    dsimp only [z]
    rw [← Real.rpow_mul_natCast hx0.le]
    norm_num
  have z3 : z^3 = x^(3/4:ℝ) := by
    dsimp only [z]
    rw [← Real.rpow_mul_natCast hx0.le]
    norm_num
  have z26 : z^26 = x^(13/2:ℝ) := by
    dsimp only [z]
    rw [← Real.rpow_mul_natCast hx0.le]
    norm_num
  have pilo : pilot n = 1/z^3 := by rw [z3]; rfl
  have hz31 : 1 ≤ z^3 := one_le_pow₀ hz
  have hp0 : 0 < pilot n := by rw [pilo]; positivity
  have hp1 : pilot n ≤ 1 := by rw [pilo]; exact one_div_le_one_div_of_le (by norm_num) hz31 |>.trans_eq (by norm_num)
  have meshraw : 2*pilot n / DiagParams.s n = 2*z := by
    rw [pilo]
    change 2*(1/z^3)/(1/x) = 2*z
    rw [←z4]
    field_simp
  have hgrid : ((mesh n + 1 : ℕ) : ℝ) ≤ 4*z := by
    unfold mesh
    rw [meshraw, Nat.cast_add, Nat.cast_one]
    linarith [(Nat.ceil_lt_add_one (show 0 ≤ 2*z by positivity)).le]
  have ht : (DiagParams.steps n : ℝ) ≤ C*z^4 := by
    rw [z4]
    exact h.steps_lin.trans (mul_le_mul_of_nonneg_right hC hx0.le)
  have hdz : (DiagParams.d n:ℝ) ≤ C*z^21 := by
    calc
      _ ≤ C*z*x^5 := hd
      _ = _ := by rw [←z4]; ring
  have hkz : (DiagParams.k n:ℝ) ≤ C*z^21 := by
    calc
      _ ≤ C*x^3 := hk
      _ = C*z^12 := by rw [←z4]; ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz (by decide)) hC0
  have nquarter : ((n : ℝ)^(1/4 : ℝ))^2 = Real.sqrt n := by
    rw [← Real.rpow_mul_natCast hn0.le, Real.sqrt_eq_rpow]
    norm_num
  have hl2 : (DiagParams.l n:ℝ)*(DiagParams.l n:ℝ) ≤ C^2*n*z^21 := by
    calc
      _ ≤ (C*(n : ℝ)^(1/4 : ℝ)*x^5)^2 := by
        rw [sq]
        exact mul_self_le_mul_self (by positivity) hl
      _ = C^2*(((n : ℝ)^(1/4 : ℝ))^2)*x^5*x^5 := by ring
      _ ≤ C^2*Real.sqrt n*Real.sqrt n*x^5 := by rw [nquarter]; gcongr
      _ = C^2*n*x^5 := by
        nlinarith only [congrArg (fun t : ℝ => C^2*t*x^5) (Real.sq_sqrt hn0.le)]
      _ = C^2*n*z^20 := by rw [←z4]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz (show 20 ≤ 21 by decide))
        (by positivity)
  have capN : finePaid n ≤ DiagParams.steps n*(mesh n+1)*
      (2*n*DiagParams.d n+DiagParams.l n*DiagParams.l n+2*n*DiagParams.k n) :=
    min_le_right _ _
  have cap : (finePaid n:ℝ) ≤ (DiagParams.steps n:ℝ)*((mesh n+1:ℕ):ℝ)*
      (2*n*(DiagParams.d n:ℝ)+(DiagParams.l n:ℝ)*(DiagParams.l n:ℝ)+2*n*(DiagParams.k n:ℝ)) := by
    exact_mod_cast capN
  have hC2 : C ≤ C^2 := by simpa using pow_le_pow_right₀ hC1 (show 1 ≤ 2 by decide)
  have hdz' := hdz.trans (mul_le_mul_of_nonneg_right hC2 (pow_nonneg hz0.le 21))
  have hkz' := hkz.trans (mul_le_mul_of_nonneg_right hC2 (pow_nonneg hz0.le 21))
  have hfine : (finePaid n:ℝ) ≤ 20*C^3*n*z^26 := by
    apply cap.trans
    calc
      _ ≤ (C*z^4)*(4*z)*(2*n*(C^2*z^21)+C^2*n*z^21+2*n*(C^2*z^21)) := by gcongr
      _ = _ := by ring
  have log2n : Real.log (2*(n:ℝ)) ≤ 2*x := by
    rw [Real.log_mul (by norm_num) hn0.ne']
    have t := Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ)≤n by exact_mod_cast (show 2≤n by omega))
    dsimp [x,DiagParams.L]
    linarith
  have logpos : 0 ≤ Real.log (2*(n:ℝ)) := Real.log_nonneg (by
    have : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1≤n by omega)
    linarith)
  have hpilot : (CrossParameters.Q n (pilot n):ℝ) ≤ 120000*n*z^26 := by
    calc
      _ ≤ _ := CrossParameters.query_bound n (by omega) _ hp0 hp1
      _ = 30000*n*(Real.log (2*(n:ℝ)))^2*(z^3)^5 := by rw [pilo]; field_simp
      _ ≤ 30000*n*(2*x)^2*(z^3)^5 := by gcongr
      _ = 120000*n*z^23 := by rw [←z4]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz (show 23 ≤ 26 by decide))
        (by positivity)
  have hrootpos : 0 < Real.sqrt (Real.log x) := Real.sqrt_pos.mpr (by linarith [h.big])
  have hroot : Real.sqrt (Real.log x) ≤ 2*z := by
    apply (Real.sqrt_le_left (by positivity : 0 ≤ 2*z)).2
    calc
      Real.log x = 4 * Real.log z := by conv_lhs => rw [←z4, Real.log_pow]; norm_num
      _ ≤ 4*z := by linarith [Real.log_le_self hz0.le]
      _ ≤ _ := by nlinarith only [mul_nonneg hz0.le (sub_nonneg.mpr hz)]
  have hcoarseR : (CrossParameters.rounds (pilot n):ℝ) ≤ 14*(x/Real.sqrt (Real.log x)) := by
    rw [CrossParameters.rounds_eq, pilo, one_div_one_div]
    push_cast
    have hc := (Nat.ceil_lt_add_one (pow_nonneg hz0.le 3)).le
    rw [←mul_div_assoc, le_div_iff₀ hrootpos]
    calc
      _ ≤ (7*z^3)*(2*z) := by gcongr; linarith
      _ = 14*x := by rw [←z4]; ring
  constructor
  · unfold paid
    push_cast
    calc
      _ ≤ _ := add_le_add hpilot hfine
      _ = (120000+20*C^3)*n*x^(13/2:ℝ) := by rw [←z26]; ring
  · unfold rounds
    push_cast
    change _ ≤ 2814*(x/Real.sqrt (Real.log x))
    have its : (DiagParams.steps n:ℝ) ≤ 1400*(x/Real.sqrt (Real.log x)) := by
      simpa only [mul_div_assoc] using h.iter
    linarith only [hcoarseR, its]

theorem rates : ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
    (paid n:ℝ) ≤ C*n*(Real.log n)^(13/2:ℝ) ∧
    (rounds n:ℝ) ≤ 2814*(Real.log n/Real.sqrt (Real.log (Real.log n))) := by
  obtain ⟨C,hC,hd⟩ := DiagActualDraws.eventual
  have hC0 : 0 < C := by linarith
  refine ⟨120000+20*C^3, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 4, DiagParameter.bounds, DiagProduct.log_absorb, hd]
    with n hn h hs dims
  exact finiteRate hn hC h hs dims.1 dims.2.1 dims.2.2

#print axioms rates
end
end Paper01.GapInterCost
