import NearAsymptotics
import NearBoards

/-! Explicit, depth-uniform constants for the nested-column lower bound.
The rounded layer sizes decrease strictly already at the endpoint z = 2. -/
namespace Paper01.PaperSix
open Filter NearBoards NearAsymptotics

variable {n r : ℕ} {q c : ℝ}

theorem sharp_sizes (hr : 0 < r) (hn : r < n) (hz : 2 ≤ (n:ℝ)^(1/(r:ℝ))) :
    Thresholds n r (size n r) := by
  refine ⟨hr, hn.le, size_zero n r, size_last n r hr, ?_⟩
  intro a ha
  have hn' : (0:ℝ) < n := by exact_mod_cast hr.trans hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hr.trans hn
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have had : ((a:ℝ)+1)/r ≤ 1 := (div_le_iff₀ hr').2 (by
    simpa using (show (a:ℝ)+1 ≤ r by exact_mod_cast ha))
  have hpow : 1 ≤ (n:ℝ)^(1-((a:ℝ)+1)/r) :=
    Real.one_le_rpow hn1 (by linarith)
  have step : (n:ℝ)^(1-(a:ℝ)/r) =
      (n:ℝ)^(1-((a:ℝ)+1)/r) * (n:ℝ)^(1/(r:ℝ)) := by
    rw [← Real.rpow_add hn']
    congr 1
    ring
  have hlow : (n:ℝ)^(1-(a:ℝ)/r) ≤ size n r a := Nat.le_ceil _
  rw [step] at hlow
  have hupp : (size n r (a+1):ℝ) < (n:ℝ)^(1-((a:ℝ)+1)/r) + 1 := by
    unfold size
    push_cast
    exact Nat.ceil_lt_add_one (Real.rpow_nonneg hn'.le _)
  have hdouble := mul_le_mul_of_nonneg_left hz (zero_le_one.trans hpow)
  have hh : (size n r (a+1):ℝ) < size n r a := by
    linarith only [hupp, hlow, hpow, hdouble]
  exact_mod_cast hh

theorem sharp_probability (hn : r < n) :
    0 ≤ (4:ℝ) / (((n:ℝ)-r) * (n:ℝ)^(1/(r:ℝ))) := by
  have hd : 0 < (n:ℝ)-r := sub_pos.mpr (by exact_mod_cast hn)
  positivity

theorem sharp_ratio (hr : 0 < r) (hn : r < n) :
    ∀ a < r, (2:ℝ) / ((n-r:ℕ):ℝ) * (size n r (a+1):ℝ) / (size n r a:ℝ) ≤
      4 / (((n:ℝ)-r) * (n:ℝ)^(1/(r:ℝ))) := by
  intro a ha
  have hd : 0 < (n:ℝ)-r := sub_pos.mpr (by exact_mod_cast hn)
  have hx := NearAsymptotics.ratio (hr.trans hn) hr ha
  rw [Real.rpow_neg (Nat.cast_nonneg n)] at hx
  rw [Nat.cast_sub hn.le, mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left hx (show 0 ≤ 2 / ((n:ℝ)-r) by positivity)).trans_eq ?_
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem sharp_tail (hr : 0 < r) (hc : 0 < c) (hz : 2 ≤ c * (n:ℝ)^(1/(r:ℝ))) :
    1/(c * (size n r (r-1):ℝ)) ≤ 1/2 := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hz' : (n:ℝ)^(1/(r:ℝ)) ≤ size n r (r-1) := by
    unfold size
    rw [Nat.cast_sub hr, Nat.cast_one, show 1-((r:ℝ)-1)/r = 1/(r:ℝ) by field_simp; ring]
    exact Nat.le_ceil _
  have hw := hz.trans (mul_le_mul_of_nonneg_left hz' hc.le)
  exact one_div_le_one_div_of_le (by norm_num) hw

theorem sharp_budget (hn : r < n) (hq : 0 ≤ q)
    (hs : (7/12:ℝ) ≤ 1/2 + (⌈12*q⌉₊:ℝ) * (4 / (((n:ℝ)-r) * (n:ℝ)^(1/(r:ℝ))))) :
    (((n:ℝ)-r) * (n:ℝ)^(1/(r:ℝ)) - 48)/576 ≤ q := by
  have hn' : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hn
  have hd : 0 < (n:ℝ)-r := sub_pos.mpr (by exact_mod_cast hn)
  have hm : (1/12:ℝ) ≤ (⌈12*q⌉₊:ℝ) * 4 / (((n:ℝ)-r) * (n:ℝ)^(1/(r:ℝ))) := by
    rw [mul_div_assoc]
    linarith only [hs]
  have hlow := (le_div_iff₀ (mul_pos hd (Real.rpow_pos_of_pos hn' _))).mp hm
  have hcap := Nat.ceil_lt_add_one (show 0 ≤ 12*q by positivity)
  linarith only [hlow, hcap]

theorem sharp_asymptotic (hn : 2*r ≤ n) (hbig : 96 ≤ n)
    (hz : 2 ≤ (n:ℝ)^(1/(r:ℝ)))
    (hq : (((n:ℝ)-r) * (n:ℝ)^(1/(r:ℝ)) - 48)/576 ≤ q) :
    (n:ℝ)^(1+1/(r:ℝ))/2304 ≤ q := by
  have hn' : 2*(r:ℝ) ≤ n := by exact_mod_cast hn
  have hbig' : (96:ℝ) ≤ n := by exact_mod_cast hbig
  have hpos : (0:ℝ) < n := by linarith
  have scale := mul_le_mul_of_nonneg_right hn' (Real.rpow_nonneg hpos.le (1/(r:ℝ)))
  have lower := mul_le_mul_of_nonneg_left hz hpos.le
  rw [Real.rpow_add hpos, Real.rpow_one]
  linarith only [hq, scale, lower, hbig']

theorem sharp_eventually (hr : 0 < r) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, r < n ∧ 2*r ≤ n ∧ 96 ≤ n ∧ 2 ≤ (n:ℝ)^(1/(r:ℝ)) ∧
      2 ≤ c * (n:ℝ)^(1/(r:ℝ)) := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have pow : Tendsto (fun n : ℕ => (n:ℝ)^(1/(r:ℝ))) atTop atTop :=
    (tendsto_rpow_atTop (show 0 < 1/(r:ℝ) by positivity)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (2*r), eventually_ge_atTop (96:ℕ),
    pow.eventually_ge_atTop 2, pow.eventually_ge_atTop (2/c)] with n hn hb hz ht
  exact ⟨by omega, hn, hb, hz, by simpa only [mul_comm] using (div_le_iff₀ hc).mp ht⟩

#print axioms sharp_sizes
#print axioms sharp_probability
#print axioms sharp_ratio
#print axioms sharp_tail
#print axioms sharp_budget
#print axioms sharp_asymptotic
#print axioms sharp_eventually
end Paper01.PaperSix
