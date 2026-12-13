import Q5Table

namespace Review
open Real Filter Thin Complexity BinaryReduction.WholeWindow
noncomputable section
namespace Rows
variable {n : ℕ} {s α : ℝ}

theorem squareRoot : ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ D,
    Row n D (√(log n/n)) c ((n:ℝ)^2*log (log n)/log n)
      ((n:ℝ)^((1:ℝ)/3)*(log n)^((2:ℝ)/3)) := by
  obtain ⟨c,hc,h⟩ := regime
  have hp : 0<(1:ℝ)/4 := by norm_num
  refine ⟨c,hc,?_⟩
  filter_upwards [h,largeLog,logs_fit,negPower hp,appendixA hp] with n hr hx hn ha alg
  intro nz D
  let x := log n
  change 16≤x at hx
  have xp : 0<x := by linarith
  have np : (0:ℝ)<n := Nat.cast_pos.mpr (NeZero.pos n)
  have x2 : x^2 ≤ (n:ℝ) :=
    (pow_le_pow_right₀ (show 1≤x by linarith) (by decide : 2≤16)).trans hn
  let s := √(x/n)
  have hs : 0<s := by unfold s; positivity
  have sq : s^2 = x/n := Real.sq_sqrt (by positivity)
  have cap : s ≤ (n:ℝ)^(-((1:ℝ)/4)) := by
    have p : x ≤ (n:ℝ)^((1:ℝ)/2) := by
      rw [← Real.sqrt_eq_rpow,Real.le_sqrt xp.le np.le]
      exact x2
    have sqb : s^2 ≤ ((n:ℝ)^(-((1:ℝ)/4)))^2 := by
      rw [sq,← Real.rpow_mul_natCast np.le,div_le_iff₀ np,← Real.rpow_add_one np.ne',
        show (-((1:ℝ)/4))*↑(2:ℕ)+1=1/2 by norm_num]
      exact p
    exact le_of_sq_le_sq sqb (by positivity)
  have d : n*s^2 = x := by rw [sq]; field_simp
  have m : RangeProof.D n s = x := by
    unfold RangeProof.D
    rw [d,sq,show log n/(x/n)=(n:ℝ) by change x/(x/n)=(n:ℝ); field_simp,
      min_eq_left (show x ≤ (n:ℝ) by nlinarith)]
  have low := log_le_log xp (show x≤1+x by linarith)
  have up := log_le_log (by positivity : 0<1+x) (show 1+x ≤ x^4 by
    have u : x^2 ≤ x^4 :=
      pow_le_pow_right₀ (show 1≤x by linarith) (by decide : 2≤4)
    nlinarith)
  rw [Real.log_pow] at up
  push_cast at up
  have r : s^(-(2:ℝ)/3)*x = (n:ℝ)^((1:ℝ)/3)*x^((2:ℝ)/3) := by
    unfold s
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity : 0 ≤ x/n),
      show (1:ℝ)/2*(-2/3)=-(1/3) by ring,Real.rpow_neg (by positivity : 0 ≤ x/n),
      Real.div_rpow xp.le np.le,inv_div,show (2:ℝ)/3=1-(1/3) by ring,Real.rpow_sub xp,Real.rpow_one]
    ring
  have hl : 0 ≤ log n := xp.le
  rw [← mul_one c]
  refine faster hs hl hc (hr D s hs (cap.trans ha)) ?_ ?_ r (alg D s hs cap)
  · rw [one_mul]
    unfold RangeProof.F
    rw [m,sq]
    change (n:ℝ)^2*log x/x ≤ n/(x/n)*log (1+x)
    field_simp
    exact low
  · unfold Dcost
    rw [d,sq]
    change n*(log (1+x)/(x/n)) ≤ 4*((n:ℝ)^2*log x/x)
    field_simp
    exact up

#print axioms squareRoot
end Rows
end
end Review

