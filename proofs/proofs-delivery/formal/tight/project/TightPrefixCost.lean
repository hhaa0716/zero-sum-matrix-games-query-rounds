import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Cost of a decoder for the publicly labelled prefix promise family.  A
line query downstairs is implemented with at most n binary cell queries.
The lemma here concerns the finite integer parameters, not the decoder. -/
namespace Paper01.TightPrefixCost
noncomputable section

def block (x : ℝ) (m : ℕ) : ℕ := ⌊(2 * Real.log x) / Real.log (m : ℝ)⌋₊
def stages (k L : ℕ) : ℕ := ⌈(L : ℝ) / k⌉₊

theorem stages_spec {k L : ℕ} (hk : 0 < k) :
    L ≤ stages k L * k := by
  have kp : (0 : ℝ) < k := by exact_mod_cast hk
  have rounded : (L : ℝ) / k ≤ (stages k L : ℝ) := Nat.le_ceil _
  exact_mod_cast (div_le_iff₀ kp).1 rounded

theorem stages_le {k L R : ℕ} (hk : 0 < k) (hcover : L ≤ R * k) :
    stages k L ≤ R := by
  have kp : (0 : ℝ) < k := by exact_mod_cast hk
  apply Nat.ceil_le.mpr ((div_le_iff₀ kp).2 ?_)
  exact_mod_cast hcover

private theorem size_log {n h L m : ℕ} (hh : 0 < h) (hm : 2 ≤ m)
    (fit : 2 * h * (h*L+1) * m^L ≤ n) :
    (L : ℝ) * Real.log m ≤ Real.log n := by
  have hp : 1 ≤ 2*h*(h*L+1) := Nat.succ_le_of_lt (by positivity)
  have np : m^L ≤ n := ((Nat.le_mul_of_pos_left _ hp)).trans fit
  have mp : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have np' : (m : ℝ)^L ≤ n := by exact_mod_cast np
  simpa only [Real.log_pow] using Real.log_le_log (pow_pos mp _) np'

/-- In the cheap-alphabet regime, a full block of k letters consumes at
most x² line queries and the number of such blocks is at most 1+x/log x. -/
theorem small {n h L m : ℕ} {x : ℝ} (hx : x = Real.log (n : ℝ))
    (hpos : 0 < x) (hy : 1 ≤ Real.log x)
    (hh : 0 < h) (hm : 2 ≤ m) (fit : 2*h*(h*L+1)*m^L ≤ n)
    (cheap : (m : ℝ) ≤ x^2) :
    let k := block x m
    let b := stages k L
    0 < k ∧ ((m^k : ℕ) : ℝ) ≤ x^2 ∧
    (b : ℝ) ≤ 1+x/Real.log x ∧
    (b : ℝ) ≤ 3*x/Real.sqrt (Real.log x) ∧
    ((b*m^k : ℕ) : ℝ) ≤ 3*x^3 := by
  let k := block x m
  let b := stages k L
  let y := Real.log x
  let v := Real.log (m:ℝ)
  have hy' : 1 ≤ y := hy
  have y0 : 0 < y := by linarith
  have v0 : 0 < v := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have mp : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have vm : v ≤ 2*y := by
    simpa only [v, y, Real.log_pow, Nat.cast_ofNat] using Real.log_le_log mp cheap
  have z1 : 1 ≤ 2*y/v := (one_le_div v0).2 vm
  have kpos : 0 < k := by
    dsimp [k, block]
    exact (Nat.one_le_floor_iff _).2 z1
  have kr : 1 ≤ (k:ℝ) := by exact_mod_cast kpos
  have kp : 0 < (k:ℝ) := by linarith
  have floorU : (k:ℝ) ≤ 2*y/v := Nat.floor_le (by linarith)
  have floorL : 2*y/v < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have kceil : y ≤ (k:ℝ)*v := by
    have c : 2*y/v ≤ 2*(k:ℝ) := by linarith
    have := (div_le_iff₀ v0).1 c
    linarith
  have kv : (k:ℝ)*v ≤ 2*y := (le_div_iff₀ v0).1 floorU
  have mk : (m:ℝ)^k ≤ x^2 := by
    apply (Real.log_le_log_iff (pow_pos mp _) (pow_pos hpos _)).1
    simpa only [Real.log_pow, Nat.cast_ofNat] using kv
  have total : (L:ℝ)*v ≤ x := by simpa only [hx,v] using size_log hh hm fit
  have stepU : (L:ℝ)/k ≤ x/y := by
    apply (div_le_div_iff₀ kp y0).2
    calc
      (L:ℝ)*y ≤ L*((k:ℝ)*v) := by gcongr
      _ = ((L:ℝ)*v)*k := by ring
      _ ≤ x*k := by gcongr
  have ceilB : (b:ℝ) < (L:ℝ)/k+1 := Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg L) kp.le)
  have bu : (b:ℝ) ≤ 1+x/y := by linarith
  have yx : y ≤ x := by linarith only [Real.log_le_sub_one_of_pos hpos]
  have sq : (Real.sqrt y)^2 = y := Real.sq_sqrt y0.le
  have rt : 0 < Real.sqrt y := Real.sqrt_pos.2 y0
  have rt1 : 1 ≤ Real.sqrt y := by simpa using Real.sqrt_le_sqrt hy'
  have rty : Real.sqrt y ≤ y := by nlinarith
  have xb : 1 ≤ x/y := (one_le_div y0).2 yx
  have byrt : (b:ℝ) ≤ 3*x/Real.sqrt y := by
    have xy : x/y ≤ x/Real.sqrt y := div_le_div_of_nonneg_left hpos.le rt rty
    rw [mul_div_assoc]
    linarith
  have ydiv : x/y ≤ x := (div_le_iff₀ y0).mpr (by nlinarith only [mul_nonneg hpos.le (sub_nonneg.mpr hy')])
  have lineB : (b:ℝ) ≤ 3*x := by linarith
  have payB := mul_le_mul lineB mk (pow_nonneg mp.le _) (by positivity : 0 ≤ 3*x)
  refine ⟨kpos,?_,bu,byrt,?_⟩
  · simpa using mk
  · push_cast
    nlinarith only [payB]

/-- Large alphabets give short blocks; separation of the two promised
values limits their number. These estimates bound the sequential walk. -/
theorem large {n h L m : ℕ} {x : ℝ} (hx : x = Real.log (n : ℝ))
    (hpos : 0 < x) (hy : 1 ≤ Real.log x)
    (hh : 0 < h) (hL : 0 < L) (hm : 2 ≤ m)
    (fit : 2*h*(h*L+1)*m^L ≤ n)
    (expensive : x^2 < (m:ℝ)) (gap : 2*(h:ℝ)*((h:ℝ)*L+1) < x) :
    ((1+2*h*L : ℕ) : ℝ) ≤ 3*x/Real.sqrt (Real.log x) ∧
    ((1+2*h*L : ℕ) : ℝ) ≤ 3*x^3 := by
  let y := Real.log x
  have y0 : 0 < y := by dsimp [y]; linarith
  have rt : 0 < Real.sqrt y := Real.sqrt_pos.2 y0
  have r1 : 1 ≤ Real.sqrt y := by simpa [y] using Real.sqrt_le_sqrt hy
  have sq : (Real.sqrt y)^2 = y := Real.sq_sqrt y0.le
  have yx : y ≤ x := by linarith only [Real.log_le_sub_one_of_pos hpos]
  have xr : Real.sqrt y ≤ x := by nlinarith
  have v : 2*y < Real.log (m:ℝ) := by
    simpa only [y,Real.log_pow,Nat.cast_ofNat] using Real.log_lt_log (pow_pos hpos 2) expensive
  have nlog : (L:ℝ)*Real.log (m:ℝ) ≤ x := by simpa only [hx] using size_log hh hm fit
  have ll : 2*y*(L:ℝ) ≤ x := by nlinarith only [mul_le_mul_of_nonneg_left v.le (Nat.cast_nonneg L), nlog]
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh
  have llr : (0 : ℝ) < L := by exact_mod_cast hL
  have g : 2*(h:ℝ)^2*L ≤ x := by nlinarith only [gap,hhr]
  have double := mul_le_mul g ll (by positivity : 0 ≤ 2*y*(L:ℝ)) hpos.le
  have time : 2*(h:ℝ)*L*Real.sqrt y ≤ x := by
    by_contra! big
    have worse := (mul_self_lt_mul_self hpos.le big)
    nlinarith only [double,worse,congrArg (fun z => 4*(h:ℝ)^2*(L:ℝ)^2*z) sq]
  have rb : 1+2*(h:ℝ)*L ≤ 3*x/Real.sqrt y := by
    apply (le_div_iff₀ rt).2
    nlinarith only [time,xr,hpos]
  have rlow : 3*x/Real.sqrt y ≤ 3*x := by
    apply (div_le_iff₀ rt).2
    nlinarith only [mul_nonneg hpos.le (sub_nonneg.mpr r1)]
  have x1 : 1 ≤ x := r1.trans xr
  have p : x ≤ x^3 := by simpa using pow_le_pow_right₀ x1 (by decide : 1 ≤ 3)
  push_cast
  exact ⟨rb,(rb.trans rlow).trans (by linarith)⟩

#print axioms small
#print axioms large

/-- A second choice in the large-alphabet regime is to search for a coupon
of h columns that is valid against the P possibly exceptional rows.  A stage
may ask for h complete columns or one full row. -/
theorem large_certificate {n h L m : ℕ} {x : ℝ} (hx : x = Real.log (n : ℝ))
    (hpos : 0 < x) (hy : 1 ≤ Real.log x)
    (hh : 0 < h) (hL : 0 < L) (hm : 2 ≤ m)
    (fit : 2*h*(h*L+1)*m^L ≤ n)
    (expensive : x^2 < (m:ℝ)) (gap : 2*(h:ℝ)*((h:ℝ)*L+1) < x) :
    ((2*(h*L+1)+1 : ℕ) : ℝ) ≤ 5*x/Real.sqrt (Real.log x) ∧
    (((2*(h*L+1)+1)*(h+1) : ℕ) : ℝ) ≤ 3*x := by
  have rb := (large hx hpos hy hh hL hm fit expensive gap).1
  have r1 : 1 ≤ Real.sqrt (Real.log x) := by simpa using Real.sqrt_le_sqrt hy
  have sq := Real.sq_sqrt (by linarith : 0 ≤ Real.log x)
  have yx := Real.log_le_sub_one_of_pos hpos
  have rt : 0 < Real.sqrt (Real.log x) := by linarith
  have xr : Real.sqrt (Real.log x) ≤ x := by nlinarith
  have lo : 1 ≤ x/Real.sqrt (Real.log x) := (one_le_div rt).2 xr
  have hhr : 1 ≤ (h:ℝ) := by exact_mod_cast hh
  have llr : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  have hl1 : 1 ≤ (h:ℝ)*L := one_le_mul_of_one_le_of_one_le hhr llr
  push_cast at rb ⊢
  constructor
  · rw [mul_div_assoc] at rb ⊢
    linarith only [rb,lo]
  · have H : (h:ℝ)+1 ≤ 2*h := by linarith
    have cmp := mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ 2*((h:ℝ)*L+1)+1)
    nlinarith only [cmp,gap, mul_nonneg (show 0≤(h:ℝ) from hhr.trans' zero_le_one) (sub_nonneg.mpr hl1)]

#print axioms large_certificate

/-- A separate terminal-bit read can be charged after all prefix batches. -/
theorem small_terminal {n h L m : ℕ} {x : ℝ} (hx : x = Real.log (n : ℝ))
    (hpos : 0 < x) (hy : 1 ≤ Real.log x)
    (hh : 0 < h) (hm : 2 ≤ m) (fit : 2*h*(h*L+1)*m^L ≤ n)
    (cheap : (m : ℝ) ≤ x^2) :
    let k := block x m
    let b := stages k L
    ((b+1 : ℕ) : ℝ) ≤ 4*x/Real.sqrt (Real.log x) ∧
    ((b*m^k+1 : ℕ) : ℝ) ≤ 4*x^3 := by
  obtain ⟨_,_,_,rb,lb⟩ := small hx hpos hy hh hm fit cheap
  have r1 : 1 ≤ Real.sqrt (Real.log x) := by simpa using Real.sqrt_le_sqrt hy
  have sq := Real.sq_sqrt (by linarith : 0 ≤ Real.log x)
  have yx := Real.log_le_sub_one_of_pos hpos
  have rt : 0 < Real.sqrt (Real.log x) := by linarith
  have xr : Real.sqrt (Real.log x) ≤ x := by nlinarith
  have lo : 1 ≤ x/Real.sqrt (Real.log x) := (one_le_div rt).2 xr
  have cub : 1 ≤ x^3 := one_le_pow₀ (r1.trans xr)
  dsimp only
  push_cast at lb ⊢
  constructor
  · rw [mul_div_assoc] at rb ⊢
    linarith
  · linarith

#print axioms small_terminal
end
end Paper01.TightPrefixCost
