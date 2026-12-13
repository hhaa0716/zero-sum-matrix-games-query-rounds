import E3Growth
import Edge2Coins
namespace RangeProof
open Real Edge2
noncomputable section

theorem cost {y s : ℝ} {n m k d : ℕ} (hy : 1000000 ≤ y) (hm : (n:ℝ) ≤ 5*m)
    (hk : k = ⌊y^2⌋₊) (hn : y^4 ≤ n) (hpow : (1+576*s^2)^d ≤ y) :
    0 < k ∧ (k:ℝ) ≤ y^2 ∧ ∃ p u : ℝ, Strict p ∧ 0 ≤ u ∧
      m*p/k ≤ 1/100 ∧ allowance s p u m d ≤ 1/4 := by
  have hy0 : 0 < y := by linarith
  have hy2 : 1000000*y ≤ y^2 := by nlinarith
  have hk1 : (k:ℝ) ≤ y^2 := by rw [hk]; exact Nat.floor_le (sq_nonneg y)
  have hk2 : y^2 < (k:ℝ)+1 := by rw [hk];exact Nat.lt_floor_add_one _
  have hk3 : 0 < (k:ℝ) := by linarith
  have hkm : (k:ℝ) ≤ m := by nlinarith [sq_nonneg (y^2-3)]
  have hm0 := hk3.trans_le hkm
  let p := (k:ℝ)/(100*m)
  let u := 240/(m:ℝ)
  have hp0 : 0 < p := by unfold p;positivity
  have hp : p ≤ 1/100 := (div_le_iff₀ (by positivity : 0 < (100:ℝ)*m)).mpr (by linarith)
  have e1 : (m:ℝ)*p/k = 1/100 := by unfold p;field_simp
  have e2 : (-(m:ℝ))*u/48 = -5 := by unfold u;field_simp;ring
  have e3 : u * drift s ^ d / p ≤ 1/20 := by
    have e : drift s ^ d ≤ y :=
      (pow_le_pow_left₀ (by unfold drift; positivity)
        (show drift s ≤ 1+576*s^2 by unfold drift;nlinarith) d).trans hpow
    calc
      _ = 24000 * drift s ^ d / k := by unfold p u;field_simp;ring
      _ ≤ _ := (div_le_iff₀ hk3).mpr (by linarith)
  refine ⟨by exact_mod_cast hk3,hk1,p,u,⟨hp0,by linarith⟩,by unfold u;positivity,e1.le,?_⟩
  unfold allowance initial
  rw [e2]
  linarith [expSmall (a:=-5) le_rfl]

theorem loss {n m d : ℕ} {s y : ℝ} (hy : 1000000 ≤ y) (hd : log y ≤ 1152*s^2*d)
    (hm : (n:ℝ) ≤ 5*m) (he : y^4 = D n s) (hs : 0 < s) :
    (1/230400)*F n s ≤ (m:ℝ)*d/8 := by
  have hy0 : 0 < y := by linarith
  have h : log (1+D n s) ≤ 5*log y := by
    rw [← he]
    have h5 : 1+y^4 ≤ y^5 := by
      have h4 : 1 ≤ y^4 := one_le_pow₀ (by linarith)
      rw [pow_succ];nlinarith
    simpa only [log_pow,Nat.cast_ofNat] using log_le_log (by positivity) h5
  unfold F
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_right hm (show 0 ≤ s^2*(d:ℝ) by positivity)]

#print axioms cost
#print axioms loss
end
end RangeProof

