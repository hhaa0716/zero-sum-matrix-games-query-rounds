import Endpoint14.TreeWeights
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Numerical parameters for the three-term lower bound of Appendix I.14.
The dimension threshold in the final statements is independent of η. -/

namespace Endpoint14.ParameterBridge

open Filter
noncomputable section

def logSize (n : ℕ) : ℝ := Real.log n
def logLogSize (n : ℕ) : ℝ := Real.log (logSize n)
def unitCount (x η : ℝ) : ℕ := ⌈x/(2+η)⌉₊

theorem growth :
    ∀ᶠ n : ℕ in atTop, 1 ≤ logLogSize n ∧ 100000 * (logLogSize n)^3 ≤ logSize n := by
  have limx : Tendsto logSize atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have limy : Tendsto logLogSize atTop atTop := Real.tendsto_log_atTop.comp limx
  filter_upwards [limx.eventually_gt_atTop 0, limy.eventually_ge_atTop 1,
    ((Real.tendsto_exp_div_pow_atTop 3).comp limy).eventually_ge_atTop 100000]
    with n hx hy hxy
  refine ⟨hy, ?_⟩
  change 100000 ≤ Real.exp (Real.log (logSize n)) / (logLogSize n)^3 at hxy
  rw [Real.exp_log hx] at hxy
  exact (le_div_iff₀ (pow_pos (by linarith : 0 < logLogSize n) 3)).mp hxy

/-- The rounding overhead of the public calibration tree and the ceiling in
the identity block are both included in the strict separation. -/
theorem gap_of_sizes {x y η : ℝ} {a L : ℕ}
    (hy : 1 ≤ y) (hxy : 100000*y^3 ≤ x) (hη₀ : 1/y ≤ η) (hη₁ : η ≤ 1)
    (hleaf : ((2^a:ℕ):ℝ)^2 ≤ η*y) (hL : (L:ℝ) ≤ x/(1024*y)) :
    (TreeWeights.denominator a (2^a*L):ℝ) ≤ η*x/64 ∧
    (TreeWeights.denominator a (2^a*L):ℝ) + unitCount x η < x/2 := by
  let h : ℕ := 2^a
  change (h:ℝ)^2 ≤ η*y at hleaf
  have hy0 : 0 < y := by linarith
  have hx0 : 0 < x := (mul_pos (by norm_num) (pow_pos hy0 3)).trans_le hxy
  have hη : 0 < η := (one_div_pos.mpr hy0).trans_le hη₀
  have hηy : 1 ≤ η*y := (div_le_iff₀ hy0).mp hη₀
  have hnat : 1 ≤ h := Nat.one_le_two_pow
  have ha : (a:ℝ) ≤ h := by exact_mod_cast (Nat.lt_two_pow_self (n := a)).le
  have h1 : 1 ≤ (h:ℝ) := by exact_mod_cast hnat
  have h2 : (h:ℝ)^2 ≤ y := hleaf.trans (by simpa using mul_le_mul_of_nonneg_right hη₁ hy0.le)
  have hh : (h:ℝ) ≤ y := by nlinarith only [h2,mul_nonneg (sub_nonneg.mpr h1) (by positivity : 0 ≤ (h:ℝ))]
  have lower : 100000*y^2 ≤ η*x := calc
    _ ≤ (100000*y^2)*(η*y) := by nlinarith only [mul_le_mul_of_nonneg_left hηy (by positivity : 0 ≤ 100000*y^2)]
    _ = η*(100000*y^3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hxy hη.le
  have one : 100000 ≤ η*x := by nlinarith only [lower, sq_nonneg (y-1), hy]
  have tree : (3*(a:ℝ)+2)*(h:ℝ)+1 ≤ 6*y^2 := calc
    _ ≤ (3*y+2)*y+1 := by gcongr; linarith
    _ ≤ _ := by nlinarith only [sq_nonneg (y-1),hy]
  have mainTerm : (h:ℝ)^2*L ≤ η*x/1024 := calc
    _ ≤ (η*y)*(x/(1024*y)) := mul_le_mul hleaf hL (Nat.cast_nonneg L) (by positivity)
    _ = _ := by field_simp
  have denNat : TreeWeights.denominator a (h*L) ≤
      (3*h)*(h*L) + (3*a+2)*h + 1 := by
    dsimp [TreeWeights.denominator,h]
    gcongr
    exact Nat.sub_le _ _
  have denReal : (TreeWeights.denominator a (h*L):ℝ) ≤
      (3*(h:ℝ))*((h:ℝ)*L)+(3*(a:ℝ)+2)*(h:ℝ)+1 := by exact_mod_cast denNat
  have D : (TreeWeights.denominator a (h*L):ℝ) ≤ η*x/64 := by
    nlinarith only [denReal, mainTerm, tree, lower]
  refine ⟨D,?_⟩
  have denom : 0 < 2+η := by linarith
  have g : (unitCount x η:ℝ) < x/(2+η)+1 := Nat.ceil_lt_add_one (div_nonneg hx0.le denom.le)
  have slack : x/(2+η) ≤ x/2 - η*x/6 := by
    apply (div_le_iff₀ denom).mpr
    nlinarith only [mul_nonneg (mul_nonneg hη.le hx0.le) (sub_nonneg.mpr hη₁)]
  change (TreeWeights.denominator a (h*L):ℝ) + (unitCount x η:ℝ) < x/2
  linarith

/-- The separation and density use the very same integer unit block.
The integer error term bounds the contribution of the core and of odd padding. -/
theorem unit_width {x y η δ : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hη : 1/y ≤ η) (hδ : δ ≤ 1/(2*x*y)) :
    1/(2*(unitCount x η:ℝ)) + δ ≤ (1+η)/x := by
  have hηpos : 0 < η := (one_div_pos.mpr hy).trans_le hη
  have hp : 0 < 2+η := by linarith
  have hg : x/(2+η) ≤ (unitCount x η:ℝ) := Nat.le_ceil _
  have hgpos : 0 < (unitCount x η:ℝ) := (div_pos hx hp).trans_le hg
  have hmain : 1/(2*(unitCount x η:ℝ)) ≤ (2+η)/(2*x) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have h := (div_le_iff₀ hp).mp hg
    linarith
  have herr : 1/(2*x*y) ≤ η/(2*x) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ hy).mp hη) hx.le
    linarith
  calc
    _ ≤ (2+η)/(2*x) + η/(2*x) := add_le_add hmain (hδ.trans herr)
    _ = _ := by field_simp; ring

theorem value_gap {x η : ℝ} {a L : ℕ} (hx : 0 < x)
    (hgap : (TreeWeights.denominator a (2^a*L):ℝ) + unitCount x η < x/2) :
    1/x < 1/(2*((TreeWeights.denominator a (2^a*L):ℝ) + unitCount x η)) := by
  have hn : 0 < TreeWeights.denominator a (2^a*L) := by unfold TreeWeights.denominator; positivity
  have hd : 0 < (TreeWeights.denominator a (2^a*L):ℝ) := by exact_mod_cast hn
  apply (div_lt_div_iff₀ hx (by positivity)).mpr
  linarith

/-- The count on the left includes one extra column, so this also bounds
the exact finite dictionary after the calibration columns have been added. -/
theorem dictionary_power {x : ℝ} {h L : ℕ}
    (hx : 2 ≤ x) (hy : 1 ≤ Real.log x) (hsmall : 64 * Real.log x ≤ x)
    (hpos : 0 < h) (hh : (h:ℝ) ≤ Real.log x)
    (hL : (L:ℝ) ≤ x / (1024 * Real.log x)) :
    ((h * ⌈x^6⌉₊^L + 2*h : ℕ) : ℝ) ≤ Real.exp (x/8) := by
  let m : ℕ := ⌈x^6⌉₊
  have x1 : 1 ≤ x := by linarith
  have x0 : 0 < x := by linarith
  have y0 : 0 < Real.log x := by linarith
  have h0 : 0 < (h:ℝ) := by exact_mod_cast hpos
  have x6 : 1 ≤ x^6 := one_le_pow₀ x1
  have mlo : x^6 ≤ (m:ℝ) := Nat.le_ceil _
  have m1 : 1 ≤ (m:ℝ) := x6.trans mlo
  have m0 : 0 < (m:ℝ) := by linarith
  have mhi : (m:ℝ) ≤ x^7 := by
    have hm : (m:ℝ) < x^6+1 := Nat.ceil_lt_add_one (by positivity)
    rw [show x^7 = x^6*x by ring]
    have hs := mul_le_mul_of_nonneg_left hx (show 0 ≤ x^6 by positivity)
    linarith
  have logm : Real.log (m:ℝ) ≤ 7 * Real.log x := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log m0 mhi
  have llen := (le_div_iff₀ (show 0 < 1024*Real.log x by positivity)).mp hL
  have logthree := Real.log_le_sub_one_of_pos (show 0 < 3*(h:ℝ) by positivity)
  have logtotal : Real.log (3*(h:ℝ)*(m:ℝ)^L) ≤ x/8 := by
    rw [Real.log_mul (by positivity) (pow_pos m0 L).ne', Real.log_pow]
    have ell := mul_le_mul_of_nonneg_left logm (Nat.cast_nonneg (α:=ℝ) L)
    linarith only [ell, llen, hsmall, hh, logthree]
  have comp := Real.exp_le_exp.mpr logtotal
  rw [Real.exp_log (show 0 < 3*(h:ℝ)*(m:ℝ)^L by positivity)] at comp
  change ((h * m^L + 2*h : ℕ) : ℝ) ≤ _
  push_cast
  have pp := mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=L) m1) h0.le
  linarith only [pp,comp]

/-- The same dimension threshold works for all choices of the leaf count,
segment length and unit block satisfying the paper's rounding bounds. -/
theorem eventual_dictionary_space :
    ∀ᶠ n : ℕ in atTop,
      let x := Real.log (n:ℝ)
      let y := Real.log x
      ∀ h L g : ℕ, 0 < h → (h:ℝ) ≤ y →
        (L:ℝ) ≤ x/(1024*y) → (g:ℝ) ≤ x+1 →
        let m := ⌈x^6⌉₊
        let K := h*m^L+2*h-1
        let T := h*L
        let N := n/2
        let R := N/(4*(T+1))
        (K+1:ℝ) ≤ (n:ℝ)^(1/8:ℝ) ∧ K+g ≤ N ∧
        3*h+g+T*R+1 ≤ N ∧ 8*((K:ℝ)+8)/(n:ℝ) ≤ 1/(2*x*y) := by
  have X : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have Y := Real.tendsto_log_atTop.comp X
  have Q := X.eventually
    (Real.isLittleO_log_id_atTop.bound (show (0:ℝ) < 1/64 by norm_num))
  have S := ((Real.tendsto_exp_div_pow_atTop 2).comp
    (X.atTop_div_const (by norm_num : (0:ℝ)<2))).eventually_ge_atTop 40000
  filter_upwards [X.eventually_ge_atTop 2, Y.eventually_ge_atTop 1, Q, S,
    eventually_ge_atTop (4:ℕ)] with n hx hy hsmall hbig hn
  let x := Real.log (n:ℝ)
  let y := Real.log x
  have x2 : 2 ≤ x := hx
  have y1 : 1 ≤ y := hy
  have x0 : 0 < x := by linarith
  have y0 : 0 < y := by linarith
  have n0 : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  change ‖y‖ ≤ (1/64:ℝ) * ‖x‖ at hsmall
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos x0, abs_of_pos y0] at hsmall
  have sm : 64*y ≤ x := by linarith
  have yx : y ≤ x := by linarith
  change 40000 ≤ Real.exp (x/2) / (x/2)^2 at hbig
  have big := (le_div_iff₀ (show 0<(x/2)^2 by positivity)).mp hbig
  let e := Real.exp (x/8)
  have e1 : 1 ≤ e := Real.one_le_exp (by positivity)
  have space : 10000*x^2*e ≤ (n:ℝ) := by
    have pe : 10000*x^2 ≤ Real.exp (x/2) := by nlinarith only [big]
    calc
      _ ≤ Real.exp (x/2) * e := mul_le_mul_of_nonneg_right pe (by positivity)
      _ = Real.exp (x/2+x/8) := (Real.exp_add _ _).symm
      _ ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
      _ = _ := Real.exp_log n0
  intro _x _y h L g hp hh hL hg
  let m := ⌈x^6⌉₊
  let K := h*m^L+2*h-1
  let T := h*L
  let N := n/2
  let R := N/(4*(T+1))
  change (K+1:ℝ) ≤ (n:ℝ)^(1/8:ℝ) ∧ K+g ≤ N ∧
    3*h+g+T*R+1 ≤ N ∧ 8*((K:ℝ)+8)/(n:ℝ) ≤ 1/(2*x*y)
  have kdef : K+1 = h*m^L+2*h := by dsimp [K]; omega
  have kr : (K:ℝ)+1 ≤ e := by
    have k := dictionary_power x2 y1 sm hp hh hL
    exact_mod_cast (show ((K+1:ℕ):ℝ) ≤ e by rwa [kdef])
  have x1 : 1 ≤ x := by linarith
  have x2lo : x ≤ x^2 := by nlinarith only [mul_le_mul_of_nonneg_right x1 x0.le]
  have lower := mul_le_mul_of_nonneg_left e1 (show 0 ≤ 10000*x^2 by positivity)
  have exlo := mul_le_mul_of_nonneg_right (show 1 ≤ x^2 by linarith) (show 0 ≤ e by linarith)
  have ksmall : 10000*(K:ℝ) ≤ (n:ℝ) := by nlinarith only [kr, exlo, space]
  have xsmall : 10000*x ≤ (n:ℝ) := by nlinarith only [x2lo, lower, space]
  have hhw : (h:ℝ) ≤ y := hh
  have gsw : (g:ℝ) ≤ x+1 := hg
  have cols : 4*(K+g) ≤ n := by
    exact_mod_cast (show 4*((K:ℝ)+g) ≤ n by linarith)
  have rows : 4*(3*h+g+1) ≤ n := by
    exact_mod_cast (show 4*(3*(h:ℝ)+g+1) ≤ n by linarith)
  have bucket : 4*(T*R) ≤ N := by
    have mulbudget := Nat.div_mul_le_self N (4*(T+1))
    change R*(4*(T+1)) ≤ N at mulbudget
    nlinarith only [mulbudget,Nat.zero_le R]
  refine ⟨?_,by dsimp [N]; omega,by dsimp [N] at *; omega,?_⟩
  · rw [Real.rpow_def_of_pos n0]
    simpa only [x,e,div_eq_mul_inv,one_mul] using kr
  · apply (div_le_div_iff₀ n0 (show 0<2*x*y by positivity)).mpr
    have k8 : (K:ℝ)+8 ≤ 9*e := by linarith
    have ky := mul_le_mul_of_nonneg_right k8 (show 0 ≤ x*y by positivity)
    have ey := mul_le_mul_of_nonneg_left yx (show 0 ≤ e*x by positivity)
    nlinarith only [ky,ey,space,mul_nonneg (sq_nonneg x) (show 0≤e by linarith)]

/-- Complete dyadic tree just below the target scale. -/
noncomputable def exponent (y η : ℝ) : ℕ :=
  Nat.log2 ⌊Real.sqrt (η * y)⌋₊

noncomputable def leaves (y η : ℝ) : ℕ := 2 ^ exponent y η

/-- Number of hidden letters in a single segment. -/
noncomputable def length (x y : ℝ) : ℕ := ⌊x / (1024 * y)⌋₊

theorem leaves_pos (y η : ℝ) : 0 < leaves y η :=
  Nat.pow_pos (by decide : 0 < 2)

theorem exponent_le_leaves (y η : ℝ) : exponent y η ≤ leaves y η :=
  (Nat.lt_pow_self (by decide : 1 < 2) : exponent y η < 2 ^ exponent y η).le

theorem dyadic_bounds {y η : ℝ} (hy : 0 < y) (hη : 1 / y ≤ η) :
    (leaves y η : ℝ) ^ 2 ≤ η * y ∧ Real.sqrt (η * y) < 2 * (leaves y η : ℝ) := by
  let r := Real.sqrt (η * y)
  let k := ⌊r⌋₊
  have hprod : 1 ≤ η * y := (div_le_iff₀ hy).mp hη
  have hr : 1 ≤ r := Real.one_le_sqrt.mpr hprod
  have hk : 1 ≤ k := Nat.le_floor (by simpa using hr)
  have le_pow : leaves y η ≤ k := by
    unfold leaves exponent
    rw [Nat.log2_eq_log_two]
    exact Nat.pow_log_le_self 2 (by omega : k ≠ 0)
  have next_pow : k < 2 * leaves y η := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) k
    simpa only [leaves, exponent, Nat.log2_eq_log_two, pow_succ, Nat.mul_comm 2] using h
  have hrlo : (leaves y η : ℝ) ≤ r :=
    le_trans (by exact_mod_cast le_pow : (leaves y η : ℝ) ≤ k) (Nat.floor_le (by linarith))
  have hrhi : (k : ℝ) + 1 ≤ 2 * (leaves y η : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt next_pow
  constructor
  · calc
      (leaves y η : ℝ) ^ 2 ≤ r ^ 2 := by gcongr
      _ = η * y := Real.sq_sqrt (by linarith)
  · exact (Nat.lt_floor_add_one r).trans_le hrhi

theorem leaves_le_y {y η : ℝ} (hy : 0 < y) (hη : 1 / y ≤ η) (hη' : η ≤ 1) :
    (leaves y η : ℝ) ≤ y := by
  have one : 1 ≤ (leaves y η : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (leaves_pos y η)
  have hsq := (dyadic_bounds hy hη).1
  have hu : η * y ≤ 1 * y := mul_le_mul_of_nonneg_right hη' hy.le
  nlinarith [mul_nonneg (sub_nonneg.mpr one) (Nat.cast_nonneg (leaves y η) : (0:ℝ) ≤ _)]

theorem length_bounds {x y : ℝ} (h : 2 ≤ x / (1024 * y)) :
    x / (1024 * y) / 2 ≤ (length x y : ℝ) ∧ (length x y : ℝ) ≤ x / (1024 * y) := by
  have hi := Nat.lt_floor_add_one (x / (1024 * y))
  unfold length
  exact ⟨by linarith, Nat.floor_le (by linarith)⟩

/-- Lower bound with the constants after rounding both the segment count
and the segment length. Holds uniformly at the endpoint η = 1/y. -/
theorem time_lower {x y η : ℝ} (hy : 0 < y) (hη : 1 / y ≤ η)
    (h : 2 ≤ x / (1024 * y)) :
    x * Real.sqrt (η / y) / 4096 ≤ ((leaves y η * length x y : ℕ) : ℝ) := by
  have hηpos : 0 < η := (one_div_pos.mpr hy).trans_le hη
  have hs : Real.sqrt (η / y) * y = Real.sqrt (η * y) := by
    rw [Real.sqrt_div hηpos.le, Real.sqrt_mul hηpos.le]
    calc
      Real.sqrt η / Real.sqrt y * y = Real.sqrt η * (y / Real.sqrt y) := by ring
      _ = _ := by rw [Real.div_sqrt]
  have hf := (dyadic_bounds hy hη).2.le
  have hl := (length_bounds h).1
  have hp := mul_le_mul (show Real.sqrt (η * y) / 2 ≤ (leaves y η : ℝ) by linarith)
    hl (by linarith : 0 ≤ x / (1024 * y) / 2) (Nat.cast_nonneg (leaves y η))
  rw [Nat.cast_mul]
  calc
    x * Real.sqrt (η / y) / 4096 =
        Real.sqrt (η * y) / 2 * (x / (1024 * y) / 2) := by
      rw [← hs]
      field_simp
      ring
    _ ≤ _ := hp

/-- The hidden row in each public bucket has this many possible slots. -/
def bucketSize (n T : ℕ) : ℕ := (n/2)/(4*(T+1))

theorem bucket_rounding {n T : ℕ} (hn : 8*(T+1) ≤ n) :
    0 < bucketSize n T ∧ n ≤ 16*(T+1)*bucketSize n T := by
  let d := 8*(T+1)
  have hd : 0 < d := by dsimp [d]; omega
  have heq : bucketSize n T = n/d := by
    rw [bucketSize, Nat.div_div_eq_div_mul]
    congr 1
    dsimp [d]
    ring
  have hR : 0 < n/d := Nat.div_pos hn hd
  have large : d ≤ d*(n/d) := by
    simpa using Nat.mul_le_mul_left d (show 1 ≤ n/d from hR)
  have rem := Nat.mod_lt n hd
  have split := Nat.div_add_mod n d
  rw [heq]
  refine ⟨hR,?_⟩
  calc
    n ≤ 2*(d*(n/d)) := by omega
    _ = _ := by dsimp [d]; ring

/-- After both roundings, the union bound for actual first queries is
at most 32 C / x². Only the address-count estimate enters this lemma. -/
theorem bucket_hit_rate {n T m : ℕ} {x C : ℝ}
    (hx : 1 ≤ x) (hC : 0 ≤ C) (hn : 16*x ≤ (n:ℝ))
    (hT : (T:ℝ) ≤ x) (hm : x^6 ≤ (m:ℝ)) :
    0 < bucketSize n T ∧
    C*n*x^3 / ((bucketSize n T:ℝ)*m) ≤ 32*C/x^2 := by
  have hx0 : 0 < x := by linarith
  have enoughR : (8:ℝ)*((T:ℝ)+1) ≤ n := by linarith
  have enough : 8*(T+1) ≤ n := by exact_mod_cast enoughR
  obtain ⟨slotpos,rounding⟩ := bucket_rounding enough
  have hslot : 0 < (bucketSize n T:ℝ) := by exact_mod_cast slotpos
  have hmpos : 0 < (m:ℝ) := (pow_pos hx0 6).trans_le hm
  have roundR : (n:ℝ) ≤ 16*((T:ℝ)+1)*(bucketSize n T:ℝ) := by exact_mod_cast rounding
  have bound : (n:ℝ) ≤ 32*x*(bucketSize n T:ℝ) :=
    roundR.trans (mul_le_mul_of_nonneg_right (by linarith) hslot.le)
  refine ⟨slotpos,?_⟩
  rw [div_le_div_iff₀ (mul_pos hslot hmpos) (pow_pos hx0 2)]
  calc
    C*n*x^3*x^2 ≤ C*(32*x*(bucketSize n T:ℝ))*x^3*x^2 := by gcongr
    _ = 32*C*(bucketSize n T:ℝ)*x^6 := by ring
    _ ≤ 32*C*(bucketSize n T:ℝ)*m := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by ring

/-- The threshold in n depends on the budget coefficient alone. The
batch count and alphabet are selected after it, uniformly in the density slack. -/
theorem eventual_bucket_hit_rate (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ T m : ℕ, (T:ℝ) ≤ Real.log n →
      (Real.log n)^6 ≤ (m:ℝ) →
      0 < bucketSize n T ∧
      C*n*(Real.log n)^3 / ((bucketSize n T:ℝ)*m) < 1/24 := by
  have lim : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [lim.eventually_ge_atTop 1, lim.eventually_gt_atTop (768*C),
    ((Real.tendsto_exp_div_pow_atTop 1).comp lim).eventually_ge_atTop 16,
    eventually_ge_atTop (1:ℕ)] with n hx hbig hpower hn
  have hnpos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hxpos : 0 < Real.log n := by linarith
  change 16 ≤ Real.exp (Real.log (n:ℝ)) / (Real.log n)^1 at hpower
  rw [Real.exp_log hnpos,pow_one] at hpower
  intro T m hT hm
  obtain ⟨hr, bound⟩ := bucket_hit_rate hx hC ((le_div_iff₀ hxpos).mp hpower) hT hm
  refine ⟨hr, bound.trans_lt ?_⟩
  apply (div_lt_iff₀ (pow_pos hxpos 2)).mpr
  nlinarith only [hbig, mul_nonneg hxpos.le (sub_nonneg.mpr hx)]

/-- All numerical choices are made from the dimension and the public density
parameter. The dimension threshold can depend on the cost constant C. -/
theorem resources (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, let x := logSize n
      let y := logLogSize n
      ∀ η : ℝ, 1/y ≤ η → η ≤ 1 →
        let a := exponent y η
        let h := leaves y η
        let L := length x y
        let T := h*L
        let m := ⌈x^6⌉₊
        let g := unitCount x η
        let D := TreeWeights.denominator a T
        let K := h*m^L+2*h-1
        let R := (n/2)/(4*(T+1))
        0 < L ∧ 2 ≤ m ∧ 0 < g ∧ 0 < R ∧
        x*Real.sqrt (η/y)/4096 ≤ (T:ℝ) ∧ (T:ℝ) ≤ x ∧
        (D:ℝ) ≤ η*x/64 ∧ (D:ℝ)+g < x/2 ∧ 1/x < 1/(2*((D:ℝ)+g)) ∧
        ((K:ℝ)+1) ≤ (n:ℝ)^(1/8:ℝ) ∧ K+g ≤ n/2 ∧ 3*h+g+T*R+1 ≤ n/2 ∧
        1/(2*(g:ℝ)) + 8*((K:ℝ)+8)/(n:ℝ) ≤ (1+η)/x ∧
        C*(n:ℝ)*x^3/((R:ℝ)*m) < 1/24 := by
  filter_upwards [growth, eventual_dictionary_space, eventual_bucket_hit_rate C hC] with n b fits hit
  let x := logSize n
  let y := logLogSize n
  have hy : 1 ≤ y := b.1
  have hy0 : 0 < y := by linarith
  have hxy : 100000*y^3 ≤ x := b.2
  have sy : y ≤ y^3 := by
    calc
      y = 1*y := by ring
      _ ≤ y^2*y := mul_le_mul_of_nonneg_right (one_le_pow₀ hy) hy0.le
      _ = _ := by ring
  have hx : 2 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have long : 2 ≤ x/(1024*y) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  dsimp only
  intro η low high
  let h := leaves y η
  let L := length x y
  let T := h*L
  let m := ⌈x^6⌉₊
  let g := unitCount x η
  have low' : 1/y ≤ η := low
  have etaPos : 0 < η := (one_div_pos.mpr hy0).trans_le low'
  have gh : (g:ℝ) ≤ x+1 := by
    have e : 0 < 2+η := by linarith
    have gmax : (g:ℝ) < x/(2+η)+1 := Nat.ceil_lt_add_one (div_nonneg hx0.le e.le)
    have smaller : x/(2+η) ≤ x := (div_le_iff₀ e).mpr (by nlinarith [mul_nonneg hx0.le etaPos.le])
    linarith
  have gpos : 0 < g := Nat.ceil_pos.mpr (div_pos hx0 (by linarith : 0 < 2+η))
  have hlen := length_bounds long
  have lpos : 0 < L := by
    have : 0 < (L:ℝ) := by change 0 < (length x y:ℝ); linarith [hlen.1]
    exact_mod_cast this
  have alphabet : 2 ≤ m := by
    have le : x^6 ≤ (m:ℝ) := Nat.le_ceil _
    have big : 2 ≤ x^6 := by calc
      (2:ℝ) ≤ 2^6 := by norm_num
      _ ≤ x^6 := by gcongr
    exact_mod_cast big.trans le
  have small : (h:ℝ) ≤ y := leaves_le_y hy0 low' high
  have timeSmall : (T:ℝ) ≤ x := calc
    _ = (h:ℝ)*(L:ℝ) := Nat.cast_mul h L
    _ ≤ y*(x/(1024*y)) := mul_le_mul small hlen.2 (Nat.cast_nonneg L) hy0.le
    _ = x/1024 := by field_simp
    _ ≤ _ := by linarith
  have gaps := gap_of_sizes hy hxy low' high (dyadic_bounds hy0 low').1 hlen.2
  have packing := fits h L g (leaves_pos y η) small hlen.2 gh
  obtain ⟨kbound,colspace,rowspace,density⟩ := packing
  have bumps := hit T m timeSmall (Nat.le_ceil _)
  exact ⟨lpos,alphabet,gpos,bumps.1,time_lower hy0 low' long,timeSmall,
    gaps.1,gaps.2,value_gap hx0 gaps.2,kbound,colspace,rowspace,
    unit_width hx0 hy0 low' density,bumps.2⟩

#print axioms resources

end
end Endpoint14.ParameterBridge
