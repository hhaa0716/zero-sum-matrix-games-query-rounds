import Edge2CoarseCoins
import Edge2CoarseSmoothLaw
import E3Growth

namespace Edge2.Coarse
open Real Filter
noncomputable section

def tension (s : Rates) :=
  1 + |log (drift s)| + |log s.p| + |log (decay s)|
theorem tensionGe (s : Rates) : 1 ≤ tension s := by
  unfold tension
  linarith [abs_nonneg (log (drift s)),abs_nonneg (log s.p),abs_nonneg (log (decay s))]
theorem step {a t : ℝ} (ha : 1 ≤ a) (ht : 4*a ≤ t) :
    ∃ d : ℕ, 0 < d ∧ (d:ℝ) ≤ t ∧ t ≤ 4*a*d ∧ (d:ℝ)*a ≤ t/2 := by
  have hp : 0 < a := by linarith
  have htp : 0 < t := by linarith
  let d := ⌊t/(2*a)⌋₊
  have lo : (d:ℝ) ≤ t/(2*a) := Nat.floor_le (by positivity)
  have hi : t/(2*a) < (d:ℝ)+1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ (by positivity)] at lo
  rw [div_lt_iff₀ (by positivity)] at hi
  have hd : 0 < (d:ℝ) := by nlinarith
  exact ⟨d,by exact_mod_cast hd,by nlinarith,by linarith,by linarith⟩

theorem growth (e : ℝ) (he : 0 < e) :
    ∀ᶠ t : ℝ in atTop, 5 ≤ t ∧ 2*t^2 ≤ exp (t/2) ∧ 32*t ≤ exp (t/2)*e^2 := by
  filter_upwards [eventually_ge_atTop (432:ℝ),eventually_ge_atTop (16/e^2)]
    with t ht he'
  have pt : 0 < t := by linarith
  have hh : t/6 ≤ exp (t/6) := by linarith [add_one_le_exp (t/6)]
  have hc := pow_le_pow_left₀ (by positivity) hh 3
  rw [← exp_nat_mul,show (↑(3:ℕ):ℝ)*(t/6)=t/2 by push_cast;ring] at hc
  have h2 : 2*t^2 ≤ exp (t/2) := by
    linarith only [hc,mul_le_mul_of_nonneg_right ht (sq_nonneg t)]
  rw [div_le_iff₀ (by positivity)] at he'
  refine ⟨by linarith,h2,?_⟩
  linarith only [mul_le_mul_of_nonneg_right h2 (sq_nonneg e),
    mul_le_mul_of_nonneg_left he' pt.le]

theorem powSafe {p a t : ℝ} {d : ℕ} (hp : 0 < p) (ha : |log p| ≤ a)
    (hd : (d:ℝ)*a ≤ t/2) :
    exp (-(t/2)) ≤ p^d ∧ p^d ≤ exp (t/2) := by
  rw [← exp_log (pow_pos hp d),log_pow,exp_le_exp,exp_le_exp]
  obtain ⟨l,r⟩ := abs_le.mp ha
  constructor
  · linarith only [hd,mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) d)]
  · exact (mul_le_mul_of_nonneg_left r (Nat.cast_nonneg d)).trans hd

theorem allow {s : Rates} {n k d : ℕ}
    (hs : OK s) (hn : 0 < (n:ℝ)) (hk : 0 < (k:ℝ)) (hkn : (k:ℝ) ≤ n)
    (hL : log n ≤ 4*tension s*k) (hb : (d:ℝ)*tension s ≤ log (log n)/2)
    (ht : 0 < log n) (hl : 4000*tension s/gap s ≤ exp (log (log n)/2)) :
    ∃ p : ℝ, Strict p ∧ (n:ℝ)*p/k ≤ 1/100 ∧ allowance s p n d ≤ 1/20 := by
  let p := (k:ℝ)/(100*n)
  have hp : 0 < p := by unfold p;positivity
  have hp' : p < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have eg : 0 < gap s := sub_pos.mpr hs.small
  have ea : 0 < tension s := by linarith [tensionGe s]
  refine ⟨p,⟨hp,hp'⟩,le_of_eq (by unfold p;field_simp),?_⟩
  have logdec : |log (decay s)| ≤ tension s := by
    unfold tension
    linarith [abs_nonneg (log (drift s)),abs_nonneg (log s.p)]
  have de := (powSafe (decayOk hs).1 logdec hb).1
  rw [div_le_iff₀ eg] at hl
  have step1 := mul_le_mul_of_nonneg_right hL (exp_pos (-(log (log n)/2))).le
  rw [show log n * exp (-(log (log n)/2)) = exp (log (log n)/2) by
    conv_lhs => lhs; rw [← exp_log ht]
    rw [← exp_add];congr 1;ring] at step1
  have st : 4000*tension s ≤ 4*tension s*k*decay s^d*gap s :=
    hl.trans (mul_le_mul_of_nonneg_right (step1.trans (mul_le_mul_of_nonneg_left de
      (by positivity))) eg.le)
  have h : 1000 ≤ (k:ℝ)*decay s^d*gap s :=
    (mul_le_mul_iff_right₀ ea).mp (by linarith)
  apply RangeProof.expSmall
  unfold delta p
  field_simp
  linarith

#print axioms allow
#print axioms growth
end
end Edge2.Coarse