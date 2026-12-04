import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rounded hidden layer sizes and the conversion from Section 10's
per-query collision estimate to its polynomial lower bound. -/
namespace Paper01.NearAsymptotics

open Filter

noncomputable def size (n r a : ℕ) : ℕ := ⌈(n:ℝ) ^ (1-(a:ℝ)/r)⌉₊

theorem size_zero (n r : ℕ) : size n r 0 = n := by simp [size]

theorem size_last (n r : ℕ) (hr : 0 < r) : size n r r = 1 := by
  have h : (r:ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  simp [size, h]

theorem size_pos {n r a : ℕ} (hn : 0 < n) : 0 < size n r a :=
  Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)

theorem size_le_dimension {n r a : ℕ} (hn : 0 < n) : size n r a ≤ n := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  apply Nat.ceil_le.mpr
  calc
    _ ≤ (n:ℝ) ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by
      have hq : 0 ≤ (a:ℝ)/r := by positivity
      linarith)
    _ = n := Real.rpow_one _

/-- Uniform over every layer, including the last rounding to one. -/
theorem ratio {n r a : ℕ} (hn : 0 < n) (hr : 0 < r) (ha : a < r) :
    (size n r (a+1):ℝ) / size n r a ≤ 2 * (n:ℝ)^(-(1/(r:ℝ))) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have had : ((a:ℝ)+1)/r ≤ 1 := (div_le_iff₀ hr').2 (by
    simpa using (show (a:ℝ)+1 ≤ r by exact_mod_cast ha))
  have hpow : 1 ≤ (n:ℝ)^(1-((a:ℝ)+1)/r) :=
    Real.one_le_rpow hn1 (by linarith)
  have hnxt : (size n r (a+1):ℝ) ≤ 2*(n:ℝ)^(1-((a:ℝ)+1)/r) := by
    unfold size
    push_cast
    have h := Nat.ceil_lt_add_one (Real.rpow_nonneg hn'.le (1-((a:ℝ)+1)/r))
    linarith
  have step : (n:ℝ)^(1-((a:ℝ)+1)/r) =
      (n:ℝ)^(1-(a:ℝ)/r) * (n:ℝ)^(-(1/(r:ℝ))) := by
    rw [← Real.rpow_add hn']
    congr 1
    ring
  have ca : (n:ℝ)^(1-(a:ℝ)/r) ≤ size n r a := Nat.le_ceil _
  have hp : 0 < (size n r a:ℝ) := by exact_mod_cast size_pos (r:=r) (a:=a) hn
  apply (div_le_iff₀ hp).mpr
  rw [step] at hnxt
  calc
    _ ≤ 2 * ((n:ℝ)^(1-(a:ℝ)/r) * (n:ℝ)^(-(1/(r:ℝ)))) := hnxt
    _ ≤ 2 * ((size n r a:ℝ) * (n:ℝ)^(-(1/(r:ℝ)))) := by gcongr
    _ = _ := by ring

private theorem power_grows {r : ℕ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => (n:ℝ)^(1/(r:ℝ))) atTop atTop := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  exact (tendsto_rpow_atTop (show 0 < 1/(r:ℝ) by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))

theorem eventual_sizes {r : ℕ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, size n r 0 = n ∧ size n r r = 1 ∧
      (∀ a, 0 < size n r a ∧ size n r a ≤ n) ∧
      ∀ a < r, size n r (a+1) < size n r a ∧
        (size n r (a+1):ℝ) / size n r a ≤ 2 * (n:ℝ)^(-(1/(r:ℝ))) := by
  filter_upwards [eventually_ge_atTop (1:ℕ), (power_grows hr).eventually_ge_atTop 3] with n hn hg
  have hnp : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨size_zero n r, size_last n r hr, fun a => ⟨size_pos hn, size_le_dimension hn⟩, ?_⟩
  intro a ha
  have hrat := ratio hn hr ha
  refine ⟨?_, hrat⟩
  have hsmall : 2 * (n:ℝ)^(-(1/(r:ℝ))) < 1 := by
    rw [Real.rpow_neg hnp.le, ← div_eq_mul_inv, div_lt_one (Real.rpow_pos_of_pos hnp _)]
    exact lt_of_lt_of_le (by norm_num : (2:ℝ) < 3) hg
  have hden : 0 < (size n r a:ℝ) := by exact_mod_cast size_pos (r:=r) (a:=a) hn
  exact_mod_cast (div_lt_one hden).mp (hrat.trans_lt hsmall)

theorem penultimate_grows {r : ℕ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => (size n r (r-1):ℝ)) atTop atTop := by
  have hrat : (0:ℝ) < r := by exact_mod_cast hr
  have hcast : ((r-1:ℕ):ℝ) = (r:ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  apply tendsto_atTop_mono (g := fun n : ℕ => (size n r (r-1):ℝ)) _ (power_grows hr)
  intro n
  unfold size
  rw [hcast, show 1-((r:ℝ)-1)/r = 1/(r:ℝ) by field_simp; ring]
  exact Nat.le_ceil _

theorem search_tail {r : ℕ} (hr : 0 < r) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, 1/(c * (size n r (r-1):ℝ)) ≤ 1/2 := by
  filter_upwards [(penultimate_grows hr).eventually_ge_atTop (2/c)] with n hn
  have h : 2 ≤ c * (size n r (r-1):ℝ) := by
    simpa [mul_comm] using (div_le_iff₀ hc).mp hn
  apply (div_le_div_iff₀ (by linarith : 0 < c * (size n r (r-1):ℝ)) (by norm_num : (0:ℝ)<2)).mpr
  linarith

/-- Under a sufficiently large dimension, the integer ceiling in the
Markov cutoff only changes the explicit constant. -/
theorem from_capped_budget {n r : ℕ} (hr : 0 < r) (hn : 96*r ≤ n) (q : ℝ) (hq : 0 ≤ q)
    (success : (7/12:ℝ) ≤ 1/2 + (⌈12*q⌉₊:ℝ) * (2*r / ((n:ℝ)-r)) * (n:ℝ)^(-(1/(r:ℝ)))) :
    (n:ℝ)^(1+1/(r:ℝ)) / (1152*r) ≤ q := by
  let u := (n:ℝ)^(1/(r:ℝ))
  have rpos : (0:ℝ) < r := by exact_mod_cast hr
  have hn' : 96*(r:ℝ) ≤ n := by exact_mod_cast hn
  have np : (0:ℝ) < n := by linarith
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have up : 0 < u := Real.rpow_pos_of_pos np _
  have u1 : 1 ≤ u := Real.one_le_rpow n1 (by positivity)
  have diff : 0 < (n:ℝ)-r := by linarith
  have phi : (1/12:ℝ) ≤ ((⌈12*q⌉₊:ℝ)*2*r) / (((n:ℝ)-r)*u) := by
    rw [Real.rpow_neg np.le] at success
    calc
      _ ≤ (⌈12*q⌉₊:ℝ)*(2*r/((n:ℝ)-r))*u⁻¹ := by linarith
      _ = _ := by field_simp [diff.ne', up.ne']
  have hm := (le_div_iff₀ (mul_pos diff up)).mp phi
  have hcap := (Nat.ceil_lt_add_one (show 0 ≤ 12*q by positivity)).le
  have hmax := mul_le_mul_of_nonneg_right hcap rpos.le
  have hscale := mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ 2*((n:ℝ)-r) by linarith) up.le
  have hbig : 96*(r:ℝ) ≤ n*u := hn'.trans (by simpa using mul_le_mul_of_nonneg_left u1 np.le)
  rw [Real.rpow_add np, Real.rpow_one, div_le_iff₀ (by positivity : (0:ℝ) < 1152*r)]
  change (n:ℝ)*u ≤ _
  linarith only [hm,hmax,hscale,hbig]

theorem eventual_query_lower {r : ℕ} (hr : 0 < r) (q : ℕ → ℝ)
    (hq : ∀ᶠ n : ℕ in atTop, 0 ≤ q n)
    (success : ∀ᶠ n : ℕ in atTop, (7/12:ℝ) ≤ 1/2 + (⌈12*q n⌉₊:ℝ) *
      (2*r / ((n:ℝ)-r)) * (n:ℝ)^(-(1/(r:ℝ)))) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1+1/(r:ℝ)) / (1152*r) ≤ q n := by
  filter_upwards [hq, success, eventually_ge_atTop (96*r)] with n hq' hs hn
  exact from_capped_budget hr hn (q n) hq' hs

#print axioms eventual_sizes
#print axioms search_tail
#print axioms eventual_query_lower
end Paper01.NearAsymptotics
