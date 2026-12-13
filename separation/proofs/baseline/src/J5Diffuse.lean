import Edge2Counts
import Edge2Fine
import E3Growth
namespace Edge2.Exact
open Finset Real Filter
noncomputable section
variable {m n k : ℕ} {s p K : ℝ}

open RangeProof
theorem spread {n m d : ℕ} {s y : ℝ} (hy : 1000000 ≤ y) (hs : 0 < s)
    (hs1 : s ≤ 1)
    (hn : 0 < (n:ℝ)) (lim : 1000000*log n ≤ √(n:ℝ)) (hm : (n:ℝ) ≤ 5*m)
    (ht : y^4 ≤ n*s^2) (hpow : (1+576*s^2)^d ≤ y)
    (hlog : 1000000000*log (3*((n:ℝ)*s^2+1)) ≤ Real.sqrt (n*s^2)) :
    ∃ (l : ℕ) (ε : ℝ), 0 < ε ∧ ε ≤ (1/24)^2 / (1+576*s^2)^d ∧ 144 ≤ l ∧
      8 ≤ (l:ℝ)*s^2*ε ∧ spreadError n m l ε ≤ 1/(n:ℝ) := by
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
  have ysq : y ≤ √(n:ℝ) := by
    rw [Real.le_sqrt hy0.le hn.le]
    nlinarith [sq_nonneg (y^2-1)]
  have sm : 1000000*log n*y ≤ n :=
    (mul_le_mul_of_nonneg_right lim hy0.le).trans
      ((mul_le_mul_of_nonneg_left ysq (sqrt_nonneg _)).trans_eq (mul_self_sqrt hn.le))
  have e : (l:ℝ)*log b + (-(m:ℝ)*ε/8) ≤ -log n := by
    have eq : (m:ℝ)*ε/8 = (m:ℝ)/(4608*y) := by unfold ε;field_simp;ring
    have hh : (l:ℝ)*log b + log n ≤ (m:ℝ)/(4608*y) := by
      apply (le_div_iff₀ (by positivity : 0 < 4608*y)).mpr
      linarith only [hmain,sm,hm,hn]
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
    exact (exp_le_exp.mpr e).trans_eq (by rw [exp_neg,exp_log hn,one_div])


def depth (n : ℕ) (s : ℝ) := ⌊log (1+D n s)/(262144*s^2)⌋₊

theorem depthBound (hl : 1 ≤ log n) (hs : 0 < s)
    (big : 1000000 ≤ fourth ((n:ℝ)*s^2)) (hn : 0 < (n:ℝ)) :
    (1+576*s^2)^(depth n s) ≤ fourth ((n:ℝ)*s^2) := by
  let t := (n:ℝ)*s^2
  have pt : 0 < t := by unfold t;positivity
  have t1 : 2 ≤ t := by
    have z := power4 pt
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1000000) big 4
    change _ ≤ fourth t ^ 4 at h
    linarith
  have pd : 0 ≤ D n s := le_min pt.le (div_nonneg (by linarith) (sq_nonneg _))
  have low : 0 ≤ log (1+D n s) := log_nonneg (by linarith)
  have high : log (1+D n s) ≤ 2*log t := by
    have z := log_le_log (by positivity : 0 < 1+D n s) (show 1+D n s ≤ t^2 by
      have e : D n s ≤ t := min_le_left ..;nlinarith)
    simpa only [log_pow,Nat.cast_ofNat] using z
  have a : (depth n s:ℝ) ≤ log (1+D n s)/(262144*s^2) := Nat.floor_le (by positivity)
  have e := (le_div_iff₀ (by positivity)).mp a
  have x : 1+576*s^2 ≤ exp (576*s^2) := by rw [add_comm];exact add_one_le_exp _
  refine (pow_le_pow_left₀ (by positivity) x _).trans ?_
  rw [← exp_nat_mul,fourth]
  apply exp_le_exp.mpr
  change _ ≤ log t/4
  linarith

theorem diffuse (hm : 0 < m) (hn : 0 < (n:ℝ)) (hl : 1 ≤ log n)
    (lim : 1000000*log n ≤ √(n:ℝ)) (hs : 0<s) (hu : s≤1/200) (hp : Strict p)
    (sz : (n:ℝ) ≤ 5*m)
    (big : 1000000 ≤ fourth ((n:ℝ)*s^2))
    (entropy : 1000000000*log (3*((n:ℝ)*s^2+1)) ≤ √((n:ℝ)*s^2)) :
    E (priorLaw m n s p) (fun B => flag (¬ Edge2.diffuse s (depth n s) B)) ≤
      1/(n:ℝ) := by
  obtain ⟨l,ε,he,small,l1,l2,err⟩ := spread big hs (by linarith) hn lim sz
    (power4 (by positivity : 0 < (n:ℝ)*s^2)).le (depthBound hl hs big hn) entropy
  exact (diffusion hm hs (by linarith) hp he small l1 l2 n).trans err

#print axioms depthBound
#print axioms diffuse
end
end Edge2.Exact