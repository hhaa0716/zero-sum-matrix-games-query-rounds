import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! An integer choice of the number of segments and their length, with
absolute constants uniform in both the precision and the query exponent. -/
namespace Paper01.FrontGeneral

private theorem floor_half (x : ℝ) (hx : 1 ≤ x) :
    1 ≤ ⌊x⌋₊ ∧ x ≤ 2 * (⌊x⌋₊ : ℝ) := by
  have hone : 1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff (by linarith : 0 ≤ x)).2 (by simpa using hx)
  have hone' : 1 ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hone
  exact ⟨hone, by linarith [Nat.lt_floor_add_one x]⟩

/-- Choose integer parameters for the board whenever `max a s ≤ 1/8`.
The reciprocal square root also covers zero exponent slack. -/
theorem rounded (a s : ℝ) (hs : 0 < s) (hu : max a s ≤ 1/8) :
    ∃ h L : ℕ, 0 < h ∧ 2 ≤ L ∧ a < 1/(L:ℝ) ∧
      s < 1/(2*(h:ℝ)*((h:ℝ)*L+1)) ∧
      1/(12*Real.sqrt (s*max a s)) ≤ (h:ℝ)*L := by
  let r := max a s
  have sr : s ≤ r := le_max_right .. 
  have ar : a ≤ r := le_max_left ..
  have hr : 0 < r := hs.trans_le sr
  let x := 1/(4*r)
  have hx : 2 ≤ x := by
    apply (le_div_iff₀ (by positivity : 0 < 4*r)).2
    change r ≤ 1/8 at hu
    linarith
  let L := ⌊x⌋₊
  have hL : 2 ≤ L := (Nat.le_floor_iff (by linarith : 0 ≤ x)).2 (by simpa using hx)
  have Ltwo : (2:ℝ) ≤ L := by exact_mod_cast hL
  have Lpos : 0 < (L:ℝ) := by linarith
  have smallL : (L:ℝ)*(4*r) ≤ 1 := (le_div_iff₀ (by positivity : 0 < 4*r)).1
    (Nat.floor_le (by linarith : 0 ≤ x))
  have largeL : 1 ≤ 2*(L:ℝ)*(4*r) := (div_le_iff₀ (by positivity : 0 < 4*r)).1
    (floor_half x (by linarith)).2
  have Lr : 1/8 ≤ (L:ℝ)*r := by linarith
  have Ls : s*(L:ℝ) ≤ 1/4 := by
    have z := mul_le_mul_of_nonneg_left sr Lpos.le
    linarith
  have eps : a < 1/(L:ℝ) := by
    apply (lt_div_iff₀ Lpos).2
    have z := mul_le_mul_of_nonneg_right ar Lpos.le
    linarith
  let y := Real.sqrt (1/(4*s*(L:ℝ)))
  have ysq : y^2 = 1/(4*s*(L:ℝ)) := Real.sq_sqrt (by positivity)
  have yone : 1 ≤ y := by
    have bound : 1 ≤ 1/(4*s*(L:ℝ)) := (le_div_iff₀ (by positivity)).2 (by linarith)
    have yp : 0 ≤ y := Real.sqrt_nonneg _
    nlinarith
  let h := ⌊y⌋₊
  have hp : 0 < h := (floor_half y yone).1
  have hp' : (1:ℝ) ≤ h := by exact_mod_cast hp
  have hp0 : 0 < (h:ℝ) := by linarith
  have hy : (h:ℝ) ≤ y := Nat.floor_le (by linarith)
  have yh : y ≤ 2*(h:ℝ) := (floor_half y yone).2
  have yid : y^2*(4*s*(L:ℝ)) = 1 := (eq_div_iff (by positivity)).1 ysq
  have hcomp := mul_le_mul_of_nonneg_right
    (sq_le_sq' (by linarith : -y ≤ (h:ℝ)) hy) (by positivity : 0 ≤ 4*s*(L:ℝ))
  have ycomp := mul_le_mul_of_nonneg_right
    (sq_le_sq' (by linarith : -(2*(h:ℝ)) ≤ y) yh) (by positivity : 0 ≤ 4*s*(L:ℝ))
  have hlarge : 1/16 ≤ (h:ℝ)^2*s*L := by nlinarith only [yid,ycomp]
  have hsmall : (h:ℝ)^2*s*L ≤ 1/4 := by nlinarith only [yid,hcomp]
  have precision : s < 1/(2*(h:ℝ)*((h:ℝ)*L+1)) := by
    apply (lt_div_iff₀ (by positivity)).2
    have haux : (h:ℝ)*L+1 ≤ (3/2)*(h:ℝ)*L := by
      have ha : 2 ≤ (h:ℝ)*L := by
        simpa using mul_le_mul hp' Ltwo (by norm_num : (0:ℝ)≤2) hp0.le
      linarith
    have z := mul_le_mul_of_nonneg_left haux (by positivity : 0 ≤ 2*(h:ℝ)*s)
    nlinarith only [z,hsmall]
  have sqroot : (Real.sqrt (s*r))^2 = s*r := Real.sq_sqrt (by positivity)
  have hmul := mul_le_mul hlarge Lr (by norm_num : (0:ℝ) ≤ 1/8)
    (by positivity : 0 ≤ (h:ℝ)^2*s*L)
  have lower : 1 ≤ ((h:ℝ)*L*(12*Real.sqrt (s*r)))^2 := by
    calc
      (1:ℝ) ≤ 144*((1/16)*(1/8)) := by norm_num
      _ ≤ 144*(((h:ℝ)^2*s*L)*((L:ℝ)*r)) := by gcongr
      _ = ((h:ℝ)*L*(12*Real.sqrt (s*r)))^2 := by
        rw [mul_pow, mul_pow 12, sqroot]; ring
  refine ⟨h,L,hp,hL,eps,precision,(div_le_iff₀ (by positivity)).2 ?_⟩
  change 1 ≤ (h:ℝ)*L*(12*Real.sqrt (s*r))
  have nonneg : 0 ≤ (h:ℝ)*L*(12*Real.sqrt (s*r)) := by positivity
  nlinarith

/-- Apply the integer hard-family theorem once for the chosen `h,L`. -/
theorem batch_lower {a s : ℝ} (hs : 0 < s) (hu : max a s ≤ 1/8) (R : ℕ)
    (hard : ∀ h L : ℕ, 0 < h → 2 ≤ L → a < 1/(L:ℝ) →
      s < 1/(2*(h:ℝ)*((h:ℝ)*L+1)) → h*L < R) :
    1/(12*Real.sqrt (s*max a s)) < (R:ℝ) := by
  obtain ⟨h,L,hh,hL,he,hs',hl⟩ := rounded a s hs hu
  have b := hard h L hh hL he hs'
  exact hl.trans_lt (by exact_mod_cast b)

/-- On the critical curve the lower bound on the least feasible batch cap
is superlinear in `k`, with a single coefficient for all `k ≥ 8`. -/
theorem critical_all (k : ℕ) (hk : 8 ≤ k) (R : ℕ)
    (hard : ∀ h L : ℕ, 0 < h → 2 ≤ L → 1/(k:ℝ) < 1/(L:ℝ) →
      1/(k:ℝ)^2 < 1/(2*(h:ℝ)*((h:ℝ)*L+1)) → h*L < R) :
    (k:ℝ)*Real.sqrt k / 12 < (R:ℝ) := by
  have hk8 : (8:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have hk1 : (1:ℝ) ≤ k := by linarith
  have chain : 1/(k:ℝ)^2 ≤ 1/(k:ℝ) :=
    one_div_le_one_div_of_le hk0 (by nlinarith [mul_nonneg hk0.le (sub_nonneg.mpr hk1)])
  have hmax : max (1/(k:ℝ)) (1/(k:ℝ)^2) = 1/(k:ℝ) := max_eq_left chain
  have half : max (1/(k:ℝ)) (1/(k:ℝ)^2) ≤ 1/8 := by
    rw [hmax]
    exact one_div_le_one_div_of_le (by norm_num) hk8
  have b := batch_lower (by positivity : 0 < 1/(k:ℝ)^2) half R hard
  rw [hmax] at b
  have product : 1/(k:ℝ)^2 * (1/(k:ℝ)) = 1/((k:ℝ)^2*k) := by
    field_simp
  rw [product, Real.sqrt_div (by norm_num : (0:ℝ)≤1), Real.sqrt_one,
    Real.sqrt_mul (sq_nonneg (k:ℝ)), Real.sqrt_sq hk0.le] at b
  convert b using 1
  field_simp

/-! Positive exponent slack allows the same bound to be written as the
minimum of the near-linear and larger-budget rates. -/
theorem scaled_min {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    1/(12*Real.sqrt (s*max a s)) =
      (1/12)*min (1/s) (1/Real.sqrt (a*s)) := by
  rcases le_total a s with h | h
  · rw [max_eq_right h, ← sq, Real.sqrt_sq hs.le]
    have cmp : Real.sqrt (a*s) ≤ s := (Real.sqrt_le_iff.mpr
      ⟨hs.le, by nlinarith [mul_le_mul_of_nonneg_right h hs.le]⟩)
    rw [min_eq_left (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (mul_pos ha hs)) cmp)]
    ring
  · rw [max_eq_left h, mul_comm s a]
    have cmp : s ≤ Real.sqrt (a*s) :=
      (Real.le_sqrt hs.le (mul_nonneg ha.le hs.le)).mpr
        (by nlinarith [mul_le_mul_of_nonneg_right h hs.le])
    rw [min_eq_right (one_div_le_one_div_of_le hs cmp)]
    ring

end Paper01.FrontGeneral
