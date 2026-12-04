import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Parameters for the transition at exponent 1/k and full gap 1/k². -/
namespace Paper01.FrontCritical
noncomputable section

def blocks (k : ℕ) := Nat.sqrt k
def layers (k : ℕ) := k / 4

theorem parameters (k : ℕ) (hk : 16 ≤ k) :
    0 < blocks k ∧ 2 ≤ layers k ∧
    1/(k:ℝ) < 1/(layers k : ℝ) ∧
    1/(k:ℝ)^2 < 1/(2*(blocks k : ℝ)*(blocks k*layers k+1 : ℕ)) ∧
    Real.sqrt k * k / 16 ≤ ((blocks k * layers k : ℕ) : ℝ) := by
  let h := blocks k
  let L := layers k
  have hpos : 1 ≤ h := Nat.le_sqrt.mpr (by omega)
  have hh : h*h ≤ k := Nat.sqrt_le k
  have hh' : k < (h+1)*(h+1) := Nat.lt_succ_sqrt k
  have Lbounds : 2 ≤ L ∧ 4*L ≤ k ∧ k ≤ 8*L ∧ L < k := by dsimp [L,layers]; omega
  have hkR : (16:ℝ) ≤ k := by exact_mod_cast hk
  have hR : (1:ℝ) ≤ h := by exact_mod_cast hpos
  have LR : (2:ℝ) ≤ L := by exact_mod_cast Lbounds.1
  have hhR : (h:ℝ)*h ≤ k := by exact_mod_cast hh
  have hhR' : (k:ℝ) < ((h:ℝ)+1)*((h:ℝ)+1) := by exact_mod_cast hh'
  have Lupper : 4*(L:ℝ) ≤ k := by exact_mod_cast Lbounds.2.1
  have Llower : (k:ℝ) ≤ 8*L := by exact_mod_cast Lbounds.2.2.1
  have hK : (h:ℝ) ≤ k := by nlinarith [mul_nonneg (sub_nonneg.mpr hR) (show (0:ℝ)≤h by positivity)]
  have d : 2*(h:ℝ)*(h*L+1) < (k:ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hhR) (show (0:ℝ)≤L by positivity),
               mul_nonneg (sub_nonneg.mpr Lupper) (show (0:ℝ)≤k by positivity),
               mul_nonneg (sub_nonneg.mpr hkR) (show (0:ℝ)≤k by positivity)]
  have sq : Real.sqrt k ≤ 2*h := by
    apply (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    nlinarith [mul_nonneg (sub_nonneg.mpr hR) (show 0≤3*(h:ℝ)+1 by positivity)]
  change 0<h ∧ 2≤L ∧ _ ∧ _ ∧ _
  refine ⟨hpos, Lbounds.1, one_div_lt_one_div_of_lt (by exact_mod_cast (show 0<L by omega))
    (by exact_mod_cast Lbounds.2.2.2), ?_, ?_⟩
  · change 1/(k:ℝ)^2 < 1/(2*(h:ℝ)*↑(h*L+1))
    push_cast
    exact one_div_lt_one_div_of_lt (by positivity) d
  · change Real.sqrt k * k / 16 ≤ ↑(h*L)
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr sq) (show 0≤(k:ℝ) by positivity),
               mul_nonneg (sub_nonneg.mpr Llower) (show 0≤(h:ℝ) by positivity)]

/-- The displayed batch lower bound outgrows any constant times k. -/
theorem defeats_linear (C : ℝ) :
    ∃ k : ℕ, 16 ≤ k ∧ C*k < ((blocks k * layers k : ℕ) : ℝ) := by
  obtain ⟨t,ht⟩ := exists_nat_gt (max 4 (16*C))
  have ht4 : (4:ℝ) < t := lt_of_le_of_lt (le_max_left ..) ht
  have htC : 16*C < t := lt_of_le_of_lt (le_max_right ..) ht
  have htN : 4 < t := by exact_mod_cast ht4
  have hk : 16 ≤ t^2 := by nlinarith only [htN, Nat.one_le_pow 2 t (by omega)]
  refine ⟨t^2,hk,lt_of_lt_of_le ?_ (parameters (t^2) hk).2.2.2.2⟩
  push_cast
  rw [Real.sqrt_sq (by positivity : 0≤(t:ℝ))]
  nlinarith [mul_pos (sub_pos.mpr htC) (show (0:ℝ)<(t:ℝ)^2 by positivity)]

end
end Paper01.FrontCritical
