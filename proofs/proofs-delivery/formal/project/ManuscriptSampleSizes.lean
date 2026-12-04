import ColumnSampling
import RowSampling
import DrawCounts
import DyadicParameters
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! Uniform, explicit constants for the rounded sample sizes in Section 2. -/
namespace Paper01.Full.ManuscriptSampleSizes

private theorem log_bounds {n : ℕ} (hn : 1 ≤ n) :
    let L := Real.log (2*(n:ℝ))
    1/2 ≤ L ∧ Real.log (4*(n:ℝ)) ≤ 2*L ∧
      Real.log (2*(n:ℝ)+1) ≤ 2*L ∧ Real.log (n:ℝ) ≤ L := by
  dsimp only
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hl : Real.log 2 ≤ Real.log (2*(n:ℝ)) := Real.log_le_log (by norm_num) (by linarith)
  have h4 : Real.log (4*(n:ℝ)) ≤ 2*Real.log (2*(n:ℝ)) := by
    rw [show 4*(n:ℝ) = 2*(2*n) by ring, Real.log_mul (by norm_num) (by positivity)]
    linarith
  exact ⟨by linarith [Real.log_two_gt_d9], h4,
    (Real.log_le_log (by positivity) (by linarith : 2*(n:ℝ)+1 ≤ 4*n)).trans h4,
    Real.log_le_log hp (by linarith)⟩

private theorem parameters {n : ℕ} (hn : 1 ≤ n) {δ ξ : ℝ}
    (hd : 0<δ) (hd1 : δ≤1) (hf : 0<ξ) (hf1 : ξ≤1) :
    let L := Real.log (2*(n:ℝ))
    let A := (δ⁻¹)^2*L^2
    let F := Real.log (2/ξ)
    1/2 ≤ (δ⁻¹)^2*L ∧ L ≤ 2*A ∧ 1/2 ≤ F ∧ -Real.log ξ ≤ F ∧
      F ≤ Real.log (2/(δ*ξ)) := by
  dsimp only
  obtain ⟨hl,_,_,_⟩ := log_bounds hn
  have di : 1 ≤ δ⁻¹ := (one_le_inv₀ hd).2 hd1
  have di2 : 1 ≤ (δ⁻¹)^2 := one_le_pow₀ di
  have dL := le_mul_of_one_le_left (by linarith : 0 ≤ Real.log (2*(n:ℝ))) di2
  have hL := mul_le_mul_of_nonneg_right (show 1 ≤ 2*((δ⁻¹)^2*Real.log (2*(n:ℝ))) by linarith)
    (by linarith : 0 ≤ Real.log (2*(n:ℝ)))
  have xi : Real.log ξ ≤ 0 := Real.log_nonpos hf.le hf1
  have grow : Real.log (2/ξ) ≤ Real.log (2/(δ*ξ)) := Real.log_le_log (by positivity)
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith))
  rw [Real.log_div (by norm_num) hf.ne'] at *
  exact ⟨by linarith, by linarith only [hL], by linarith [Real.log_two_gt_d9],
    by linarith [Real.log_two_gt_d9], grow⟩

private theorem net_bound {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hd : 0<δ) (hd1 : δ≤1) :
    (ColumnSampling.netSize n δ:ℝ) ≤ 260*((δ⁻¹)^2*Real.log (2*(n:ℝ))) := by
  have nr : (1:ℝ) ≤ n := by exact_mod_cast hn
  have p := parameters hn hd hd1 (by norm_num : (0:ℝ)<1) le_rfl
  have h4 := (log_bounds hn).2.1
  have h4pos : 0 ≤ Real.log (4*(n:ℝ)) := Real.log_nonneg (by linarith)
  unfold ColumnSampling.netSize
  push_cast
  rw [show 4*Real.log (4*(n:ℝ))/(2*(δ/8)^2) = 128*(δ⁻¹)^2*Real.log (4*n) by
    field_simp; ring]
  linarith only [Nat.ceil_lt_add_one (show 0 ≤ 128*(δ⁻¹)^2*Real.log (4*(n:ℝ)) by positivity),
    mul_le_mul_of_nonneg_left h4 (show 0 ≤ 128*(δ⁻¹)^2 by positivity), p.1]

/-- The actual rounded count used by the column covering probability theorem,
including both safety increments. The constant is independent of every parameter. -/
theorem columns {n : ℕ} (hn : 1 ≤ n) {D δ ξ : ℝ}
    (hD : 1≤D) (hd : 0<δ) (hd1 : δ≤1) (hf : 0<ξ) (hf1 : ξ≤1) :
    (ColumnSampling.sampleSize n n D δ ξ:ℝ) ≤
      2100*(D/δ)*((δ⁻¹)^2*(Real.log (2*(n:ℝ)))^2 + Real.log (2/(δ*ξ))) := by
  let L := Real.log (2*(n:ℝ))
  let A := (δ⁻¹)^2*L^2
  let B := Real.log (2/(δ*ξ))
  let E := (ColumnSampling.netSize n δ:ℝ)*Real.log (2*(n:ℝ)+1)+Real.log (n:ℝ)-Real.log ξ
  have nr : (1:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hl,_,h3,hnl⟩ := log_bounds hn
  obtain ⟨_,ha,hF,hfL,hLB⟩ := parameters hn hd hd1 hf hf1
  have l3pos : 0 ≤ Real.log (2*(n:ℝ)+1) := Real.log_nonneg (by linarith)
  have l2pos : 0 ≤ Real.log (2*(n:ℝ)) := by linarith
  have prod := mul_le_mul (net_bound hn hd hd1) h3 l3pos
    (by positivity : 0 ≤ 260*((δ⁻¹)^2*Real.log (2*(n:ℝ))))
  have e : E ≤ 522*A + B := by
    dsimp [E,A,L,B]; linarith only [prod,ha,hnl,hfL,hLB]
  have e0 : 0 ≤ E := by
    dsimp [E]; linarith [mul_nonneg (Nat.cast_nonneg (ColumnSampling.netSize n δ)) l3pos,
      Real.log_nonneg nr, Real.log_nonpos hf.le hf1]
  have q : 1 ≤ D/δ := (one_le_div hd).2 (hd1.trans hD)
  have Bhalf : 1/2 ≤ B := hF.trans hLB
  have q0 : 0 ≤ D/δ := by linarith
  have B0 : 0 ≤ B := by linarith
  have AA : 0 ≤ A := by dsimp [A]; positivity
  have upper := mul_le_mul_of_nonneg_left e (show 0 ≤ 4*(D/δ) by positivity)
  have qb := le_mul_of_one_le_left B0 q
  have bound := Nat.ceil_lt_add_one (mul_nonneg (show 0 ≤ 4*(D/δ) by positivity) e0)
  change ((⌈E/(δ/(4*D))⌉₊+1:ℕ):ℝ) ≤ 2100*(D/δ)*(A+B)
  have Dpos : 0 < D := by linarith
  rw [show E/(δ/(4*D)) = 4*(D/δ)*E by field_simp]
  push_cast
  nlinarith only [upper,qb,bound,Bhalf,mul_nonneg q0 AA]

/-- The two ceilings printed in the row lemma, for any group size 1 ≤ m ≤ n. -/
theorem rows {m n : ℕ} (hm : 1 ≤ m) (hmn : m≤n) {δ η ξ : ℝ}
    (hd : 0<δ) (hd1 : δ≤1) (he : 0<η) (he1 : η≤1) (hf : 0<ξ) (hf1 : ξ≤1) :
    let k := ⌈2*Real.log (4*(m:ℝ))/δ^2⌉₊
    (⌈((k:ℝ)*Real.log (n:ℝ)-Real.log ξ)/η⌉₊:ℝ) ≤
      8*η⁻¹*((δ⁻¹)^2*(Real.log (2*(n:ℝ)))^2+Real.log (2/ξ)) := by
  let k := ⌈2*Real.log (4*(m:ℝ))/δ^2⌉₊
  let L := Real.log (2*(n:ℝ))
  let A := (δ⁻¹)^2*L^2
  let F := Real.log (2/ξ)
  have hn := hm.trans hmn
  have mr : (1:ℝ) ≤ m := by exact_mod_cast hm
  have mn : (m:ℝ) ≤ n := by exact_mod_cast hmn
  have nl := Real.log_nonneg (mr.trans mn)
  have h4p : 0 ≤ Real.log (4*(m:ℝ)) := Real.log_nonneg (by linarith)
  have h4 := (Real.log_le_log (by positivity : (0:ℝ)<4*m)
    (by linarith : 4*(m:ℝ) ≤ 4*n)).trans (log_bounds hn).2.1
  obtain ⟨hscale,_,hF,hel,_⟩ := parameters hn hd hd1 hf hf1
  have k_bound : (k:ℝ) ≤ 6*((δ⁻¹)^2*L) := by
    dsimp [k,L]
    rw [show 2*Real.log (4*(m:ℝ))/δ^2 = 2*(δ⁻¹)^2*Real.log (4*m) by field_simp]
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ 2*(δ⁻¹)^2*Real.log (4*(m:ℝ)) by positivity),
      mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2*(δ⁻¹)^2 by positivity), hscale]
  have l0 : 0 ≤ L := by linarith [(log_bounds hn).1]
  have kk := mul_le_mul k_bound (log_bounds hn).2.2.2 nl
    (by positivity : 0 ≤ 6*((δ⁻¹)^2*L))
  let E := (k:ℝ)*Real.log (n:ℝ)-Real.log ξ
  have e : E ≤ 6*A+F := by
    dsimp [E,A,F,L]
    dsimp [L] at kk
    linarith only [kk,hel]
  have e0 : 0 ≤ E := by
    dsimp [E]; linarith [mul_nonneg (Nat.cast_nonneg k) nl, Real.log_nonpos hf.le hf1]
  have i1 : 1 ≤ η⁻¹ := (one_le_inv₀ he).2 he1
  have i0 : 0 ≤ η⁻¹ := by positivity
  have fhalf : 1/2 ≤ F := hF
  have f0 : 0 ≤ F := by linarith
  have aa : 0 ≤ A := by dsimp [A]; positivity
  change (⌈E/η⌉₊:ℝ) ≤ 8*η⁻¹*(A+F)
  rw [div_eq_mul_inv]
  nlinarith only [Nat.ceil_lt_add_one (mul_nonneg e0 i0),mul_le_mul_of_nonneg_right e i0,
    le_mul_of_one_le_left f0 i1, fhalf, mul_nonneg i0 aa]

#print axioms columns
#print axioms rows

/-- The operational draw count used by the two dense algorithms is bounded
by the stand-alone column covering lemma's count. -/
theorem actual_columns {n : ℕ} (hn : 1 ≤ n) {D δ ξ : ℝ}
    (hD : 1≤D) (hd : 0<δ) (hd1 : δ≤1) (hf : 0<ξ) (hf1 : ξ≤1) :
    (DrawCounts.columnDraws n (DrawCounts.netSize n δ) D δ ξ:ℝ) ≤
      2100*(D/δ)*((δ⁻¹)^2*(Real.log (2*(n:ℝ)))^2 + Real.log (2/(δ*ξ))) := by
  suffices h : DrawCounts.columnDraws n (DrawCounts.netSize n δ) D δ ξ ≤
      ColumnSampling.sampleSize n n D δ ξ from
    (Nat.cast_le.mpr h).trans (columns hn hD hd hd1 hf hf1)
  have hk : DrawCounts.netSize n δ ≤ ColumnSampling.netSize n δ := by
    unfold ColumnSampling.netSize DrawCounts.netSize
    rw [show 4*Real.log (4*(n:ℝ))/(2*(δ/8)^2) = 128*(δ⁻¹)^2*Real.log (4*n) by
      field_simp; ring]
    omega
  have lc : 0 ≤ Real.log (2*(n:ℝ)+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have Dpos : 0 < D := by linarith
  unfold DrawCounts.columnDraws ColumnSampling.sampleSize
  apply Nat.le_succ_of_le
  apply Nat.ceil_mono
  rw [show ∀ e:ℝ, e/(δ/(4*D)) = 4*D/δ*e by intro e; field_simp]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hkr : (DrawCounts.netSize n δ:ℝ) ≤ (ColumnSampling.netSize n δ:ℝ) := by exact_mod_cast hk
  linarith only [mul_le_mul_of_nonneg_right hkr lc]

/-- For fixed precision and failure budget the physical draws are
O(n^a log²(2n)); a=1/4 gives the intermediate bound on page 6. -/
theorem fixed_columns {δ ξ : ℝ} (hd : 0<δ) (hd1 : δ≤1) (hf : 0<ξ) (hf1 : ξ≤1) :
    ∃ C>0, ∀ n : ℕ, 1≤n → ∀ a : ℝ, 0≤a → a≤1 →
      (DrawCounts.columnDraws n (DrawCounts.netSize n δ) (2^Upper.clippingExponent n a) δ ξ:ℝ) ≤
        C*(n:ℝ)^a*(Real.log (2*(n:ℝ)))^2 := by
  let F := Real.log (2/(δ*ξ))
  have fg := parameters (n:=1) (by decide) hd hd1 hf hf1
  have fhalf : 1/2 ≤ F := fg.2.2.1.trans fg.2.2.2.2
  have f0 : 0≤F := by linarith
  refine ⟨2100*1024/δ*((δ⁻¹)^2+4*F), by positivity, ?_⟩
  intro n hn a ha ha1
  let L := Real.log (2*(n:ℝ))
  have lhalf : 1/2 ≤ L := (log_bounds hn).1
  have l2 : 1 ≤ 4*L^2 := by nlinarith [sq_nonneg (L-1/2)]
  have ef : (δ⁻¹)^2*L^2+F ≤ ((δ⁻¹)^2+4*F)*L^2 := by
    linarith only [mul_le_mul_of_nonneg_right l2 f0]
  have g := Upper.clipping_factor_growth hn ha ha1
  have count := actual_columns hn (one_le_pow₀ (by norm_num : (1:ℝ)≤2)) hd hd1 hf hf1
      (D := 2^Upper.clippingExponent n a)
  calc
    _ ≤ 2100*((2:ℝ)^Upper.clippingExponent n a/δ)*((δ⁻¹)^2*L^2+F) := count
    _ ≤ 2100*((1024*(n:ℝ)^a)/δ)*(((δ⁻¹)^2+4*F)*L^2) := by
      apply mul_le_mul _ ef (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right g hd.le) (by norm_num)
    _ = _ := by ring

#print axioms actual_columns
#print axioms fixed_columns

/-- Each of the two empirical estimates in Section 3 includes one extra
draw to make the empirical support nonempty. -/
theorem empirical {n : ℕ} (hn : 1 ≤ n) {δ ξ : ℝ}
    (hd : 0<δ) (hd1 : δ≤1) (hf : 0<ξ) (hf1 : ξ≤1) :
    ((DrawCounts.empiricalDraws n δ ξ + 1:ℕ):ℝ) ≤ 5*(δ⁻¹)^2*Real.log (2*(n:ℝ)/ξ) := by
  have pos : 0 < (2*(n:ℝ)) := by exact_mod_cast (show 0 < 2*n by omega)
  rw [Real.log_div pos.ne' hf.ne']
  have Lhalf := (log_bounds hn).1
  have L' : 1/2 ≤ Real.log (2*(n:ℝ))-Real.log ξ := by linarith [Real.log_nonpos hf.le hf1]
  have di : 1 ≤ (δ⁻¹)^2 := one_le_pow₀ ((one_le_inv₀ hd).2 hd1)
  have grow := le_mul_of_one_le_left (show 0 ≤ Real.log (2*(n:ℝ))-Real.log ξ by linarith) di
  unfold DrawCounts.empiricalDraws
  push_cast
  linarith only [grow, L', Nat.ceil_lt_add_one (show 0 ≤
    (δ⁻¹)^2*(Real.log (2*(n:ℝ))-Real.log ξ) by linarith only [grow,L'])]

#print axioms empirical
end Paper01.Full.ManuscriptSampleSizes
