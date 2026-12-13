import Edge2Counts
import E3Growth
namespace RangeProof
open Real Edge2
noncomputable section

theorem spread {n m d : ℕ} {s y : ℝ} (hy : 1000000 ≤ y) (hs : 0 < s)
    (hs1 : s ≤ 1) (hm : (n:ℝ) ≤ 5*m)
    (ht : y^4 ≤ n*s^2) (hpow : (1+576*s^2)^d ≤ y)
    (hlog : 1000000000*log (3*((n:ℝ)*s^2+1)) ≤ Real.sqrt (n*s^2)) :
    ∃ (l : ℕ) (ε : ℝ), 0 < ε ∧ ε ≤ (1/24)^2 / (1+576*s^2)^d ∧ 144 ≤ l ∧
      8 ≤ (l:ℝ)*s^2*ε ∧ spreadError n m l ε ≤ 1/20 := by
  have hy0 : 0 < y := by linarith
  have hss : s^2 ≤ 1 := by nlinarith
  have hy2 : 1000000*y ≤ y^2 := by nlinarith
  have hyn : y^4 ≤ n := ht.trans (mul_le_of_le_one_right (Nat.cast_nonneg n) hss)
  have big : 46080*y ≤ m := by nlinarith [sq_nonneg (y^2-1)]
  let l := ⌈4608*y/s^2⌉₊
  have low : 4608*y ≤ (l:ℝ)*s^2 :=
    (div_le_iff₀ (by positivity : 0 < s^2)).mp (Nat.le_ceil _)
  have high : (l:ℝ)*s^2 ≤ 4609*y := by
    have e : (l:ℝ) < 4608*y/s^2+1 := Nat.ceil_lt_add_one (by positivity)
    have e' := (lt_div_iff₀ (by positivity : 0 < s^2)).mp
      (show (l:ℝ)-1 < 4608*y/s^2 by linarith)
    linarith
  have hl : 144 ≤ (l:ℝ) := by nlinarith [mul_le_of_le_one_right (Nat.cast_nonneg l) hss]
  have hl0 : 0 < (l:ℝ) := by linarith
  have ratio : 3*((n:ℝ)+l)/l ≤ 3*((n:ℝ)*s^2+1) := by
    apply (div_le_iff₀ hl0).mpr
    nlinarith only [mul_le_mul_of_nonneg_left
      (show 1 ≤ (l:ℝ)*s^2 by linarith) (Nat.cast_nonneg n)]
  have hsq : y^2 ≤ Real.sqrt (n*s^2) := by
    rw [Real.le_sqrt (by positivity) (by positivity),← pow_mul]
    exact ht
  let b := 3*((n:ℝ)+l)/l
  have hb : 0 < b := by unfold b;positivity
  have hL : 1000000000*log b ≤ Real.sqrt (n*s^2) := by
    linarith [Real.log_le_log hb ratio]
  have hmain : 9216*y*((l:ℝ)*log b) ≤ m := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < s^2)
    have e1 := mul_le_mul_of_nonneg_left hL (show 0 ≤ (l:ℝ)*s^2*y by positivity)
    have e2 := mul_le_mul_of_nonneg_right high (show 0 ≤ y*Real.sqrt (n*s^2) by positivity)
    have e3 := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg ((n:ℝ)*s^2))
    rw [Real.mul_self_sqrt (by positivity)] at e3
    have e4 := mul_le_mul_of_nonneg_right hm (sq_nonneg s)
    nlinarith only [e1,e2,e3,e4, show 0 ≤ (n:ℝ)*s^2 by positivity]
  let ε := 1/(576*y)
  have e : (l:ℝ)*log b + (-(m:ℝ)*ε/8) ≤ -5 := by
    have eq : (m:ℝ)*ε/8 = (m:ℝ)/(4608*y) := by unfold ε;field_simp;ring
    have hh : (l:ℝ)*log b + 5 ≤ (m:ℝ)/(4608*y) := by
      apply (le_div_iff₀ (by positivity : 0 < 4608*y)).mpr
      nlinarith only [big,hmain]
    linarith
  refine ⟨l,ε,by unfold ε; positivity,?_,by exact_mod_cast hl,?_,?_⟩
  · apply le_trans _ (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ (1/24)^2)
      (by positivity) hpow)
    unfold ε
    exact le_of_eq (by field_simp;ring)
  · unfold ε
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith
  · have hl' : 0 < l := by exact_mod_cast hl0
    refine (spreadSimple n m hl' ε).trans ?_
    change b^l * _ ≤ _
    have eb : b^l = exp (l*log b) := by rw [exp_nat_mul,exp_log hb]
    rw [eb,← Real.exp_add]
    exact expSmall e

#print axioms spread
end
end RangeProof

