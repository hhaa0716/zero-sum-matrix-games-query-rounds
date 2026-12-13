import R5Deep
import R5Space
import R5Growth

namespace RoundBudget
open Matched Real Finset Paper01 Paper01.FirstReadNormalForm Paper01.Adaptive
open scoped Classical
noncomputable section
variable {n R : ℕ} {s p q : ℝ}
variable {r z k t j : ℕ} {d : ℝ}
variable [NeZero n] [NeZero z]
open MeasureTheory Paper01.ValueQueryModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {D : BinaryReduction.WholeWindow.InputClass}

omit [NeZero n] in
theorem short (hp : 0<p) (hd : 100 ≤ d) (scale : p⁻¹ ≤ d)
    (hn : 1 < (n:ℝ)) (hq : 1 ≤ q) (hq' : d ≤ 100*q^2)
    (hdeep : 256 ≤ depth n q) :
    ∀ b ≤ (depth n q - 120)/7, (limit p d b:ℝ) ≤ log n := by
  intro b hb
  have l := growth hp hd scale b
  have t := star_factor (by norm_num : (1:ℝ) ≤ 100) (one_le_pow₀ hq (n:=2))
  have a := star_sq hq
  have c : star 100 ≤ 100 := star_le.mpr (by have z := tower_bound 100; norm_num at z;linarith)
  have e := star_log hn
  have h := star_mono hq'
  by_contra! bad
  have y := star_mono (by linarith : log n ≤ (limit p d b:ℝ)+d)
  unfold depth at hb hdeep
  omega

omit [NeZero n] in
theorem space_for_digit (hn : 1200 ≤ log (n:ℝ))
    (hr : (r:ℝ) ≤ log (log n)) (hq : q ≤ log (log n)) :
    100*r*(q+log n) ≤ (⌈(log (n:ℝ))^3⌉₊:ℝ) := by
  have u := log_le_sub_one_of_pos (by linarith : 0<log (n:ℝ))
  apply le_trans _ (Nat.le_ceil ((log (n:ℝ))^3))
  have a := mul_le_mul_of_nonneg_left (by linarith : q+log n ≤ 2*log (n:ℝ))
    (show 0 ≤ (r:ℝ) from Nat.cast_nonneg _)
  have b := mul_le_mul_of_nonneg_right (by linarith : (r:ℝ) ≤ log (n:ℝ))
    (by linarith : 0 ≤ log (n:ℝ))
  linarith only [a,b,mul_le_mul_of_nonneg_right hn (sq_nonneg (log (n:ℝ))),sq_nonneg (log (n:ℝ))]

theorem tiny (hn : 1200 ≤ log (n:ℝ)) (hn1 : 1 < (n:ℝ)) (he : 300 ≤ log (log n))
    (hs : 0<s) (hs1 : s<1/2) (hslog : 1 ≤ s*log n)
    (hq : 1 ≤ q) (sq : 1/s ≤ q) (hq' : q ≤ log (log n)) (hdeep : 256 ≤ depth n q)
    (alg : FirstReadAlgorithm (n:=n) μ D .value s R (n*q)) :
    (depth n q:ℝ) ≤ 56*R*s := by
  let r := ⌊1/(2*s)⌋₊
  have rt : 1 ≤ 1/(2*s) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have rp : 0 < r := Nat.le_floor (by simpa using rt)
  have r1 : (1:ℝ) ≤ r := by exact_mod_cast rp
  have rb : (r:ℝ)*(2*s) ≤ 1 := (le_div_iff₀ (by positivity)).mp
    (Nat.floor_le (by positivity : 0 ≤ 1/(2*s)))
  have ra : 1 < ((r:ℝ)+1)*(2*s) := (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  have rs := mul_le_mul_of_nonneg_right r1 hs.le
  have rs1 : 1 ≤ 4*(r:ℝ)*s := by linarith
  have rq : (r:ℝ) ≤ q := le_of_mul_le_mul_right
    (by linarith [(div_le_iff₀ hs).mp sq]) hs
  let d := 100*r*q
  have hd : 100 ≤ d := by unfold d; nlinarith only [mul_le_mul r1 hq (by norm_num) (by linarith)]
  have dq : d ≤ 100*q^2 := by unfold d;linarith only [mul_le_mul_of_nonneg_right rq (by linarith : 0≤q)]
  have pd : (s/4)⁻¹ ≤ d := by
    rw [inv_div]
    apply (div_le_iff₀ hs).mpr
    unfold d
    linarith only [mul_le_mul_of_nonneg_right r1 (mul_nonneg (by linarith : 0≤q) hs.le),(div_le_iff₀ hs).mp sq]
  have gap : 2*(s/4)+s < 1/(r:ℝ) := by
    rw [lt_div_iff₀ (by linarith : 0<(r:ℝ))]
    linarith
  let k := (depth n q - 120)/7
  have z0 : 0 < ⌈(log (n:ℝ))^3⌉₊ := Nat.ceil_pos.mpr (by positivity)
  let : NeZero (⌈(log (n:ℝ))^3⌉₊) := ⟨z0.ne'⟩
  have v : r*k < R := deep (by positivity) (by linarith) (by linarith : 0<d)
    (wide_fit hn he (rq.trans hq')) (wide_tail hn hslog) gap
    (short (by positivity) hd pd hn1 hq dq hdeep) le_rfl
    (space_for_digit hn (rq.trans hq') hq') rp alg
  have kb : depth n q ≤ 14*k := by unfold k;omega
  have kn : (depth n q:ℝ) ≤ 14*(k:ℝ) := by exact_mod_cast kb
  have vl : (r:ℝ)*k < R := by exact_mod_cast v
  linarith only [kn,mul_le_mul_of_nonneg_right rs1 (Nat.cast_nonneg (α:=ℝ) k),
    mul_lt_mul_of_pos_right vl hs]

#print axioms short
#print axioms tiny
end
end RoundBudget

