import Q5Table

namespace Review
open Real Filter Thin Complexity BinaryReduction.WholeWindow
noncomputable section
namespace Rows
variable {n : ℕ} {s α : ℝ}

theorem polynomial (hα : 0<α) (hβ : α<1/2) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ D,
    Row n D ((n:ℝ)^(-α)) c ((n:ℝ)^((1:ℝ)+2*α)*log n)
      ((n:ℝ)^(2*α/3)*log n) := by
  obtain ⟨c,hc,h⟩ := regime
  let b := min (1-2*α) (2*α)
  have bp : 0<b := lt_min (by linarith) (by positivity)
  refine ⟨c*b,by positivity,?_⟩
  filter_upwards [h,largeLog,negPower hα,appendixA hα,eventually_ge_atTop (2:ℕ)]
    with n hr hl ha alg n2
  intro nz D
  have np : (0:ℝ)<n := by positivity
  have n2' : (2:ℝ)≤n := by exact_mod_cast n2
  have n1 : (1:ℝ)≤n := by linarith
  let s := (n:ℝ)^(-α)
  have hs : 0<s := by unfold s; positivity
  change s ≤ 1/4 at ha
  have p : n*s^2 = (n:ℝ)^((1:ℝ)-2*α) := by
    unfold s
    rw [← Real.rpow_mul_natCast np.le,show (1:ℝ)-2*α=1+(-α)*↑(2:ℕ) by push_cast;ring,
      Real.rpow_add np,Real.rpow_one]
  have q : 1/s^2 = (n:ℝ)^(2*α) := by
    unfold s
    rw [← Real.rpow_mul_natCast np.le,one_div,← Real.rpow_neg np.le]
    congr 1;push_cast;ring
  have m : (n:ℝ)/s^2 = (n:ℝ)^((1:ℝ)+2*α) := by
    rw [Real.rpow_add np,Real.rpow_one,← q,← div_eq_mul_one_div]
  have lb : (n:ℝ)^b ≤ RangeProof.D n s := by
    refine le_min ?_ ?_
    · rw [p]
      exact rpow_le_rpow_of_exponent_le n1 (min_le_left _ _)
    · rw [div_eq_mul_one_div,q]
      exact (rpow_le_rpow_of_exponent_le n1 (min_le_right _ _)).trans
        (le_mul_of_one_le_left (by positivity) (by linarith))
  have ll := log_le_log (by positivity : 0 < (n:ℝ)^b)
    (lb.trans (show RangeProof.D n s ≤ 1+RangeProof.D n s by linarith))
  rw [Real.log_rpow np] at ll
  have top : 1+n*s^2 ≤ (n:ℝ)^2 := by
    have u : s^2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left u np.le]
  have lu := log_le_log (by positivity : 0 < 1+n*s^2) top
  rw [Real.log_pow] at lu
  push_cast at lu
  refine faster hs (by linarith) hc (hr D s hs ha) ?_ ?_ ?_ (alg D s hs le_rfl)
  · unfold RangeProof.F
    rw [m]
    linarith only [mul_le_mul_of_nonneg_left ll (show 0 ≤ (n:ℝ)^((1:ℝ)+2*α) by positivity)]
  · have u : log (1+n*s^2) ≤ 4*log n := by linarith
    unfold Dcost
    rw [show n*(log (1+n*s^2)/s^2)=(n:ℝ)/s^2*log (1+n*s^2) by ring,m]
    linarith only [mul_le_mul_of_nonneg_left u (show 0 ≤ (n:ℝ)^((1:ℝ)+2*α) by positivity)]
  · rw [← Real.rpow_mul np.le,show (-α)*(-(2:ℝ)/3)=2*α/3 by ring]

#print axioms polynomial
end Rows
end
end Review

