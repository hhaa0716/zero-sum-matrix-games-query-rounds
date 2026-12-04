import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Paper01.TightGeneralParams
noncomputable section
open Filter

def x (n : ℕ) : ℝ := Real.log n
def t (s : ℝ) : ℝ := 1/s
def eta (s : ℝ) : ℝ := s/8
def width (n : ℕ) (s : ℝ) : ℕ := ⌈x n * t s⌉₊
def blocks (s : ℝ) : ℕ := ⌈1024*t s⌉₊
def steps (n : ℕ) (s : ℝ) : ℕ := blocks s * width n s
def envelope (n : ℕ) (s : ℝ) : ℝ := (1+eta s)^width n s
def draws (n : ℕ) (s : ℝ) : ℕ := ⌈envelope n s * Real.log (48*(steps n s:ℝ))⌉₊
def rounds (s : ℝ) : ℕ := 2*blocks s
def paid (n : ℕ) (s : ℝ) : ℕ := blocks s*((width n s*draws n s)^2+2*n*width n s)

theorem finite {n : ℕ} {s : ℝ} (hn : 24 ≤ n) (hx : 1 ≤ x n)
    (hs : 0 < s) (hs1 : s ≤ 1) :
    0 < width n s ∧ 0 < blocks s ∧ 1 ≤ envelope n s ∧
    envelope n s*Real.log (48*(steps n s:ℝ)) ≤ (draws n s:ℝ) ∧
    128*Real.log (6*(2*(n:ℝ))^2)/s^2 ≤ (steps n s:ℝ) := by
  have ht : 1 ≤ t s := (le_div_iff₀ hs).mpr (by linarith)
  have ht0 : 0 < t s := by linarith
  have hx0 : 0 < x n := by linarith
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hb : 1024*t s ≤ (blocks s:ℝ) := Nat.le_ceil _
  have hw : x n*t s ≤ (width n s:ℝ) := Nat.le_ceil _
  have hW : 0 < width n s := by exact_mod_cast (lt_of_lt_of_le (mul_pos hx0 ht0) hw)
  have hB : 0 < blocks s := by exact_mod_cast (show 0 < (blocks s:ℝ) by linarith)
  refine ⟨hW,hB,one_le_pow₀ (by unfold eta; linarith : 1 ≤ 1+eta s),Nat.le_ceil _,?_⟩
  have h24 : Real.log (24:ℝ) ≤ x n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hl : Real.log (6*(2*(n:ℝ))^2) ≤ 3*x n := by
    rw [show 6*(2*(n:ℝ))^2 = 24*(n:ℝ)^2 by ring,
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    change Real.log 24 + _ * x n ≤ 3*x n
    norm_num
    linarith
  unfold steps
  push_cast
  calc
    _ = 128*Real.log (6*(2*(n:ℝ))^2)*(t s)^2 := by unfold t; ring
    _ ≤ 128*(3*x n)*(t s)^2 := by gcongr
    _ ≤ (1024*t s)*(x n*t s) := by nlinarith only [mul_nonneg hx0.le (sq_nonneg (t s))]
    _ ≤ _ := mul_le_mul hb hw (by positivity) (by positivity)

private theorem absorb : ∀ᶠ n : ℕ in atTop, 18*(x n)^3 ≤ Real.exp (x n/8) := by
  have hx : Tendsto x atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht : Tendsto (fun n => x n/8) atTop atTop := hx.atTop_div_const (by norm_num)
  have hz := ((Real.tendsto_exp_div_pow_atTop 3).comp ht).eventually_ge_atTop (9216:ℝ)
  filter_upwards [hx.eventually_gt_atTop (0:ℝ),hz] with n hn h
  change 9216 ≤ Real.exp (x n/8) / (x n/8)^3 at h
  have hh := (le_div_iff₀ (show 0<(x n/8)^3 by positivity)).mp h
  calc
    _ = 9216*(x n/8)^3 := by ring
    _ ≤ _ := hh

private theorem round_and_envelope {n : ℕ} {s : ℝ}
    (hx : 2 ≤ x n) (hs : 0<s) (hs1 : s≤1) :
    (width n s:ℝ) ≤ 2*x n*t s ∧
    (blocks s:ℝ) ≤ 1025*t s ∧
    (steps n s:ℝ) ≤ 2050*x n*(t s)^2 ∧
    envelope n s ≤ Real.exp (3*x n/16) := by
  have ht : 1 ≤ t s := (le_div_iff₀ hs).mpr (by linarith)
  have hx0 : 0 < x n := by linarith
  have ht0 : 0 < t s := by linarith
  have hw := (Nat.ceil_lt_add_one (mul_nonneg hx0.le ht0.le)).le
  change (width n s:ℝ) ≤ _ at hw
  have hb := (Nat.ceil_lt_add_one (show 0 ≤ 1024*t s by positivity)).le
  change (blocks s:ℝ) ≤ _ at hb
  have hxt : 1 ≤ x n*t s := one_le_mul_of_one_le_of_one_le (by linarith) ht
  have hw' : (width n s:ℝ) ≤ 2*x n*t s := by linarith
  have hb' : (blocks s:ℝ) ≤ 1025*t s := by linarith
  refine ⟨hw',hb',?_,?_⟩
  · unfold steps
    push_cast
    calc
      _ ≤ (1025*t s)*(2*x n*t s) := by gcongr
      _ = _ := by ring
  · have he : 0≤eta s := by unfold eta; positivity
    unfold envelope
    calc
      _ ≤ (Real.exp (eta s))^(width n s) := by
        apply pow_le_pow_left₀ (by linarith) _ _
        linarith [Real.add_one_le_exp (eta s)]
      _ = Real.exp ((width n s:ℝ)*eta s) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        calc
          _ ≤ (x n * t s+1)*eta s := mul_le_mul_of_nonneg_right hw he
          _ = (x n+s)/8 := by unfold t eta; field_simp
          _ ≤ _ := by linarith

/-- One dimension threshold applies to every precision for which reading
the entire input would exceed the target near-linear (in n) budget. -/
theorem resources : ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, 0<s → s≤1 →
    x n*(t s)^2 ≤ n →
    (rounds s:ℝ) ≤ 2050/s ∧
    (paid n s:ℝ) ≤ 6150*n*x n/s^2 := by
  have hxlim : Tendsto x atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hxlim.eventually_ge_atTop 2, absorb, eventually_ge_atTop 98400]
    with n hx ha hn
  intro s hs hs1 hbudget
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hx0 : 0 < x n := by linarith
  have ht : 1 ≤ t s := (le_div_iff₀ hs).mpr (by linarith)
  have ht0 : 0 < t s := by linarith
  obtain ⟨hw,hb,hT,hH⟩ := round_and_envelope hx hs hs1
  obtain ⟨hW,hB,h1,_,_⟩ := finite (n:=n) (by omega) (by linarith) hs hs1
  have hT0 : 0 < (steps n s:ℝ) := by exact_mod_cast (Nat.mul_pos hB hW)
  have hT1 : 1 ≤ (steps n s:ℝ) := by exact_mod_cast (show 1 ≤ steps n s from Nat.mul_pos hB hW)
  have hTx : (steps n s:ℝ) ≤ 2050*n := by linarith only [hT,hbudget]
  have hl : Real.log (48*(steps n s:ℝ)) ≤ 2*x n := by
    have hz := Real.log_le_log (show 0<48*(steps n s:ℝ) by positivity)
      (show 48*(steps n s:ℝ) ≤ 98400*n by linarith)
    rw [Real.log_mul (by norm_num : (98400:ℝ) ≠ 0) hn0.ne'] at hz
    have hnum : Real.log (98400:ℝ) ≤ x n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    change Real.log (48*(steps n s:ℝ)) ≤ Real.log 98400 + x n at hz
    linarith
  have hlogpos : 0 ≤ Real.log (48*(steps n s:ℝ)) := Real.log_nonneg (by linarith)
  let E := Real.exp (3*x n/16)
  have hE : 1 ≤ E := by unfold E; rw [Real.one_le_exp_iff]; positivity
  have hd0 := (Nat.ceil_lt_add_one (mul_nonneg (by linarith : 0≤envelope n s) hlogpos)).le
  change (draws n s:ℝ) ≤ _ at hd0
  have hd : (draws n s:ℝ) ≤ 3*x n*E := by
    have hp : envelope n s * Real.log (48*(steps n s:ℝ)) ≤ E*(2*x n) :=
      mul_le_mul hH hl hlogpos (by linarith)
    have hxE : 1 ≤ x n * E := one_le_mul_of_one_le_of_one_le (by linarith) hE
    linarith only [hd0,hp,hxE]
  have hnexp : Real.exp (x n) = n := Real.exp_log hn0
  have hsq : (Real.exp (x n/2))^2 = (n:ℝ) := by
    rw [pow_two, ← Real.exp_add,show x n/2+x n/2=x n by ring,hnexp]
  have htsq : (t s)^2 ≤ (n:ℝ) := by
    calc
      _ ≤ x n*(t s)^2 := le_mul_of_one_le_left (sq_nonneg _) (by linarith)
      _ ≤ _ := hbudget
  have htt : t s ≤ Real.exp (x n/2) := by nlinarith [Real.exp_pos (x n/2)]
  have hsmall : (width n s:ℝ) * (draws n s:ℝ)^2 ≤ (n:ℝ) := by
    calc
      _ ≤ (2*x n * Real.exp (x n/2))*(3*x n*E)^2 := by gcongr; exact hw.trans (by gcongr)
      _ = (18*(x n)^3) * (Real.exp (x n/2)*E*E) := by ring
      _ ≤ Real.exp (x n/8) * (Real.exp (x n/2)*E*E) := by gcongr
      _ = _ := by
        unfold E
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← hnexp]
        congr 1
        ring
  have hrect : ((width n s:ℝ)*(draws n s:ℝ))^2 ≤ (n:ℝ)*(width n s:ℝ) := by
    calc
      _ = (width n s:ℝ)*((width n s:ℝ)*(draws n s:ℝ)^2) := by ring
      _ ≤ (width n s:ℝ)*n := by gcongr
      _ = _ := by ring
  constructor
  · unfold rounds
    push_cast
    calc
      _ ≤ 2*(1025*t s) := by gcongr
      _ = _ := by unfold t; ring
  · unfold paid
    push_cast
    calc
      _ ≤ (blocks s:ℝ)*((n:ℝ)*(width n s:ℝ)+2*(n:ℝ)*(width n s:ℝ)) := by gcongr
      _ = (3*(n:ℝ))*(steps n s:ℝ) := by unfold steps; push_cast; ring
      _ ≤ (3*(n:ℝ))*(2050*x n*(t s)^2) := by gcongr
      _ = _ := by unfold t; ring

#print axioms finite
#print axioms resources
end
end Paper01.TightGeneralParams
