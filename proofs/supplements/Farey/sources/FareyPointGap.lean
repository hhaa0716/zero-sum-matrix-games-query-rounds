import GapRationalReadout
/-! Local spacing of a specified rational value from the public denominator grid. -/
namespace Paper01.FareyPointGap
open Paper01.GapRationalReadout
theorem point_gap {D q : ℕ} {v t : ℝ} {a : ℤ} (hq : 0<q) (hv : v*(q:ℝ)=a)
    (ht : BoundedFraction D t) (ne : t≠v) : 1/((q:ℝ)*D) ≤ |t-v| := by
  obtain ⟨c,b,hb,bd,hc⟩ := ht
  have qpos : (0:ℝ)<q := by exact_mod_cast hq
  have bpos : (0:ℝ)<b := by exact_mod_cast hb
  have bD : (b:ℝ)≤D := by exact_mod_cast bd
  have pos := mul_pos qpos bpos
  have eq : (t-v)*((q:ℝ)*b) = ((c*(q:ℤ)-a*(b:ℤ):ℤ):ℝ) := by
    push_cast
    rw [←hv,←hc]
    ring
  have realNe : ((c*(q:ℤ)-a*(b:ℤ):ℤ):ℝ) ≠ 0 := by
    rw [←eq]
    exact mul_ne_zero (sub_ne_zero.mpr ne) pos.ne'
  have intNe : c*(q:ℤ)-a*(b:ℤ)≠0 := by exact_mod_cast realNe
  have one : (1:ℤ) ≤ |c*(q:ℤ)-a*(b:ℤ)| := by
    have := abs_pos.mpr intNe
    omega
  have oneR : (1:ℝ) ≤ |((c*(q:ℤ)-a*(b:ℤ):ℤ):ℝ)| := by exact_mod_cast one
  rw [←eq, abs_mul,abs_of_pos pos] at oneR
  apply (div_le_iff₀ (mul_pos qpos (bpos.trans_le bD))).mpr
  exact oneR.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bD qpos.le) (abs_nonneg _))
#print axioms point_gap
end Paper01.FareyPointGap
