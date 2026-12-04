import Endpoint14.ParameterBridge

/-! Parameters for the one-positive-entry dictionary of Appendix I.14.
The dictionary has t+1 tags for each candidate of length t-1. One of the
two inputs uses t occupied rows, and the other uses twice as many. -/
namespace Endpoint14.OneParameters

open Filter ParameterBridge

noncomputable section

structure Ready (C x y : ℝ) (n k R m cap : ℕ) : Prop where
  dimension : 2 ≤ n
  xPos : 0 < x
  alphabet : 2 ≤ m
  buckets : 0 < R
  capPos : 0 < cap
  timeLower : x/(64*y) ≤ ((k+1 : ℕ) : ℝ)
  rowSpace : 2*(k+2)*R+1 ≤ n/2
  colSpace : (k+3)*m^(k+1) ≤ n/2
  conflict : (cap:ℝ)/((R:ℝ)*m) < 1/6
  accuracy : 2*(1/(2*x)) < 1/(4*((k+2 : ℕ):ℝ))
  budget : C*(n:ℝ)*x^3 ≤ (cap:ℝ)/12

/-- For the public tagged-word dictionary the logarithm of its exact
column count, including a factor two for the phase pairing, fits in x. -/
theorem dictionary_space {n t m : ℕ} {x y : ℝ}
    (hn : 0 < n) (hx : 4 ≤ x) (hy : 1 ≤ y)
    (logn : Real.log (n:ℝ) = x) (logx : Real.log x = y)
    (ht : (t:ℝ) ≤ x/(16*y)) (hm : m = ⌈x^6⌉₊) :
    (t+1)*m^(t-1) ≤ n/2 := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hx6 : 1 ≤ x^6 := one_le_pow₀ hx1
  have mlo : x^6 ≤ (m:ℝ) := hm ▸ Nat.le_ceil _
  have mpos : 0 < (m:ℝ) := by linarith
  have mhi : (m:ℝ) ≤ x^7 := by
    have round : (m:ℝ) < x^6+1 := hm ▸ Nat.ceil_lt_add_one (by positivity)
    rw [show x^7 = x^6*x by ring]
    have big := mul_le_mul_of_nonneg_left (by linarith : 2 ≤ x) (show 0 ≤ x^6 by positivity)
    linarith
  have logm : Real.log (m:ℝ) ≤ 7*y := by
    simpa only [Real.log_pow, Nat.cast_ofNat, logx] using Real.log_le_log mpos mhi
  have timeBound := (le_div_iff₀ (show 0 < 16*y by positivity)).mp ht
  have ty := mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α:=ℝ) t)
  have expBound : ((t-1:ℕ):ℝ) ≤ t := by exact_mod_cast Nat.sub_le t 1
  have logBound : Real.log (2*((t:ℝ)+1)*(m:ℝ)^(t-1)) ≤ x := by
    rw [Real.log_mul (by positivity) (pow_pos mpos _).ne', Real.log_pow]
    have tag := Real.log_le_sub_one_of_pos (show 0 < 2*((t:ℝ)+1) by positivity)
    have word := mul_le_mul_of_nonneg_left logm (Nat.cast_nonneg (α:=ℝ) (t-1))
    have len := mul_le_mul_of_nonneg_right expBound (show 0 ≤ 7*y by positivity)
    linarith only [timeBound,ty,tag,word,len,hx]
  have bound := Real.exp_le_exp.mpr logBound
  rw [Real.exp_log (show 0 < 2*((t:ℝ)+1)*(m:ℝ)^(t-1) by positivity),
      ← logn, Real.exp_log (show 0 < (n:ℝ) by exact_mod_cast hn)] at bound
  have natBound : 2*(t+1)*m^(t-1) ≤ n := by exact_mod_cast bound
  rw [Nat.mul_assoc] at natBound
  omega

/-- The integer floor, alphabet, buckets and hard cap are those of the
paper. For every fixed C the same choices work in every sufficiently large
dimension, including odd dimensions. -/
theorem paper_parameters (C : ℝ) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, let x := logSize n
      let y := logLogSize n
      let t := ⌊x/(16*y)⌋₊
      Ready C x y n (t-2) ((n/2)/(4*t)) ⌈x^6⌉₊ ⌈12*C*(n:ℝ)*x^3⌉₊ := by
  filter_upwards [growth, eventual_bucket_hit_rate (12*C+1) (by linarith),
    eventually_ge_atTop (2:ℕ)] with n growthN hits hn
  dsimp only
  let x := logSize n
  let y := logLogSize n
  let z := x/(16*y)
  let t := ⌊z⌋₊
  let k := t-2
  let m := ⌈x^6⌉₊
  let R := (n/2)/(4*t)
  let cap := ⌈12*C*(n:ℝ)*x^3⌉₊
  change Ready C x y n k R m cap
  have hy : 1 ≤ y := growthN.1
  have hxy : 100000*y^3 ≤ x := growthN.2
  have hy0 : 0 < y := by linarith
  have hy3 : y ≤ y^3 := by
    calc
      y = 1*y := (one_mul y).symm
      _ ≤ y^2*y := mul_le_mul_of_nonneg_right (one_le_pow₀ hy) hy0.le
      _ = _ := by ring
  have hx : 2 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hz : 4 ≤ z := (le_div_iff₀ (by positivity : 0 < 16*y)).mpr (by linarith)
  have hz0 : 0 ≤ z := by linarith
  have ht : 4 ≤ t := Nat.le_floor (by simpa using hz)
  have tfloor : (t:ℝ) ≤ z := Nat.floor_le (by linarith)
  have ztop : z < (t:ℝ)+1 := Nat.lt_floor_add_one _
  have kt : k+2 = t := by dsimp [k]; omega
  have len : k+1 = t-1 := by omega
  have realLen : ((k+1 : ℕ):ℝ)+1 = (t:ℝ) := by exact_mod_cast kt
  have zprod : z*(16*y) = x := div_mul_cancel₀ _ (by positivity)
  have zsmall : z*16 ≤ x := by
    have h := mul_le_mul_of_nonneg_left hy (show 0 ≤ z*16 by positivity)
    nlinarith only [h,zprod]
  have long : x/(64*y) ≤ ((k+1:ℕ):ℝ) := by
    have e : x/(64*y) = z/4 := by dsimp [z]; ring
    rw [e]
    linarith
  have nOne : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have nPos : 0 < (n:ℝ) := by linarith
  have hr := hits (k+1) m (by change ((k+1:ℕ):ℝ) ≤ x; linarith) (Nat.le_ceil _)
  have equalR : bucketSize n (k+1) = R := by
    change (n/2)/(4*(k+2)) = (n/2)/(4*t)
    rw [kt]
  rw [equalR] at hr
  have hR : 0 < R := hr.1
  have hm : 2 ≤ m := by
    have e : x^6 ≤ (m:ℝ) := Nat.le_ceil _
    have two : 2 ≤ x^6 := by calc
      (2:ℝ) ≤ 2^6 := by norm_num
      _ ≤ x^6 := by gcongr
    exact_mod_cast two.trans e
  have rmpos : 0 < (R:ℝ)*m := by
    exact_mod_cast Nat.mul_pos hR (by omega : 0 < m)
  have room : R*(4*t) ≤ n/2 := Nat.div_mul_le_self (n/2) (4*t)
  have rows : 2*(k+2)*R+1 ≤ n/2 := by
    rw [kt]
    have positive := Nat.mul_pos (by omega : 0 < t) hR
    nlinarith only [room,positive]
  have reserve : 1 ≤ (n:ℝ)*x^3 := by
    calc
      1 = (1:ℝ)*1 := by norm_num
      _ ≤ (n:ℝ)*x^3 := mul_le_mul nOne (one_le_pow₀ (by linarith : 1 ≤ x))
        zero_le_one (Nat.cast_nonneg n)
  have capBase : 0 < 12*C*(n:ℝ)*x^3 := by positivity
  have capPos : 0 < cap := Nat.ceil_pos.mpr capBase
  have rounded : (cap:ℝ) < 12*C*(n:ℝ)*x^3+1 := Nat.ceil_lt_add_one capBase.le
  have capUp : (cap:ℝ) ≤ (12*C+1)*(n:ℝ)*x^3 := by nlinarith only [rounded,reserve]
  have capLo : 12*C*(n:ℝ)*x^3 ≤ (cap:ℝ) := Nat.le_ceil _
  have conflict : (cap:ℝ)/((R:ℝ)*m) < 1/6 := calc
    _ ≤ ((12*C+1)*(n:ℝ)*x^3)/((R:ℝ)*m) := div_le_div_of_nonneg_right capUp rmpos.le
    _ < 1/24 := hr.2
    _ < _ := by norm_num
  have separation : 2*(1/(2*x)) < 1/(4*((k+2:ℕ):ℝ)) := by
    rw [show 2*(1/(2*x)) = 1/x by field_simp [hx0.ne'], kt]
    have tp : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
    apply (div_lt_div_iff₀ hx0 (by positivity)).mpr
    linarith
  have cols : (t+1)*m^(t-1) ≤ n/2 := by
    exact dictionary_space (by omega) (by linarith : 4 ≤ x) hy rfl rfl tfloor rfl
  refine ⟨hn,hx0,hm,hR,capPos,long,rows,?_,conflict,separation,?_⟩
  · have tag : k+3 = t+1 := by omega
    rwa [tag,len]
  · linarith only [capLo]

end
end Endpoint14.OneParameters
