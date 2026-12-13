import RateScaleBase
import V2Scale
import PriSize

namespace Matched.Center
open Filter Real
noncomputable section
set_option maxHeartbeats 500000

private theorem rate_progression :
    ∀ᶠ n : ℕ in atTop, 1 ≤ (n:ℝ) ∧ 0 < log n ∧
      ∀ u : ℝ, 0 ≤ u → u ≤ 4*log n → 10000 * (10^12*rK^4*u^3)^4 ≤ (n:ℝ) := by
  let K : ℝ := 10^13*rK^4
  have r1 : 1 ≤ rK := by unfold rK; linarith [one_le_exp (show (0:ℝ) ≤ 12000 by norm_num)]
  have K1 : 1 ≤ K := by unfold K; linarith [one_le_pow₀ (n:=4) r1]
  have kp : 0 < K := by linarith
  filter_upwards [Matched.dominates (show (0:ℝ) < 1/12 by norm_num)
    (show 0 < K*4 by positivity),eventually_ge_atTop (2:ℕ)] with n hn hn2
  have n2 : 2 ≤ (n:ℝ) := by exact_mod_cast hn2
  have n1 : 1 ≤ (n:ℝ) := by linarith
  have lp : 0 < log n := log_pos (by linarith)
  refine ⟨n1, lp, ?_⟩
  intro u hu ub
  have kk : K ≤ K^3 := by simpa using pow_le_pow_right₀ K1 (show 1 ≤ 3 by decide)
  have e : K*u^3 ≤ (K*4*log n)^3 := calc
    _ ≤ K^3 * u^3 := mul_le_mul_of_nonneg_right kk (by positivity)
    _ = (K*u)^3 := (mul_pow _ _ _).symm
    _ ≤ _ := pow_le_pow_left₀ (by positivity)
      (by rw [mul_assoc K 4 (log n)]; exact mul_le_mul_of_nonneg_left ub kp.le) _
  calc
    _ = (K*u^3)^4 := by unfold K; ring
    _ ≤ ((K*4*log n)^3)^4 := pow_le_pow_left₀ (by positivity) e 4
    _ = (K*4*log n)^12 := (pow_mul _ 3 4).symm
    _ ≤ ((n:ℝ)^((1:ℝ)/12))^12 := pow_le_pow_left₀ (by positivity) hn _
    _ = (n:ℝ) := by rw [←Real.rpow_mul_natCast (Nat.cast_nonneg _)]; norm_num

private theorem rate_ratio {n H r T s : ℝ} (hn : 1 ≤ n) (hp : 0 < H)
    (ht : 10000*T^4 ≤ n) (hs : (n*s^2)^2 ≤ n)
    (e : n*r^2/H = T*s^2) :
    n*r^2 ≤ H ∧ n*(n*r^2/H)^4 ≤ 1/10000 := by
  have np : 0 < n := by linarith
  have z : n*s^4 ≤ 1 := by
    apply le_of_mul_le_mul_left _ np
    calc
      _ = (n*s^2)^2 := by ring
      _ ≤ n := hs
      _ = _ := by ring
  have z2 : (n*s^4)^2 ≤ 1 := by simpa using pow_le_pow_left₀ (by positivity) z 2
  have b : n*(n*r^2/H)^4 ≤ 1/10000 := by
    rw [e,le_div_iff₀ (by norm_num : (0:ℝ)<10000)]
    calc
      _ = (10000*T^4)*(n*s^8) := by ring
      _ ≤ n*(n*s^8) := mul_le_mul_of_nonneg_right ht (by positivity)
      _ = (n*s^4)^2 := by ring
      _ ≤ 1 := z2
  refine ⟨(div_le_one hp).mp ?_,b⟩
  by_contra! h
  have lo := mul_le_mul hn (one_le_pow₀ (n:=4) h.le) zero_le_one np.le
  linarith

private theorem rate_budget {n r H θ t : ℝ} (hn : 0 < n) (hθ : 0 ≤ θ)
    (hθ' : θ ≤ 1) (ht : 0 ≤ t) (hrad : n*r^2 ≤ H)
    (e : r^2*θ*H = t/250000) :
    64*r^4*n*θ^2 + 1024*r^2*θ*(H+n*r^2) ≤ t := by
  have a : n*r^2*θ ≤ H := (mul_le_of_le_one_right (by positivity) hθ').trans hrad
  have b := mul_le_mul_of_nonneg_left a (show 0 ≤ r^2*θ by positivity)
  have c := mul_le_mul_of_nonneg_left hrad (show 0 ≤ r^2*θ by positivity)
  linarith only [b,c,e,ht]

theorem spareGrowth : ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, 0 < s → s < 1 →
    wideCut ≤ n*s^2 → (n*s^2)^2 ≤ (n:ℝ) →
    let D := log (2+n*s^2)
    let θ := 1000000*D/(n*s^2)
    let r := rK * relU n s * s
    let H := threshold n s
    (n:ℝ)*r^2 ≤ H ∧ (n:ℝ)*((n:ℝ)*r^2/H)^4 ≤ 1/10000 ∧
    64*r^4*n*θ^2 + 1024*r^2*θ*(H+n*r^2) ≤ log n := by
  filter_upwards [rate_progression] with n hn
  obtain ⟨n1,lp,ht⟩ := hn
  have np : 0 < (n:ℝ) := by linarith
  intro s hs _ hcut hsq D θ r H
  have hD : 10^6 ≤ D := by
    unfold D
    apply (le_log_iff_exp_le (by positivity)).mpr
    unfold wideCut at hcut
    linarith
  have D1 : 1 ≤ D := by linarith
  have Dp : 0 < D := by linarith
  have up : 0 < relU n s := by change 0 < 4 * log n / D; positivity
  have rp : 0 < rK := by unfold rK; positivity
  have hp : 0 < H := by unfold H threshold; positivity
  have ub : relU n s ≤ 4*log n := div_le_self (by positivity) D1
  have tp : 0 < θ := by unfold θ; positivity
  have tb : θ ≤ 1 := (Pri.scalar (show 0 < n*s^2 by positivity) rfl hD).trans
    (exp_le_one_iff.mpr (by linarith))
  have e : (n:ℝ)*r^2/H = (10^12*rK^4*relU n s^3)*s^2 := by
    unfold H threshold r
    field_simp
  obtain ⟨h1,h2⟩ := rate_ratio n1 hp (ht _ up.le ub) hsq e
  refine ⟨h1,h2,rate_budget np tp.le tb lp.le h1 ?_⟩
  unfold H threshold r θ
  field_simp
  unfold relU D
  unfold D at Dp
  field_simp [Dp.ne']
  ring

#print axioms spareGrowth
end
end Matched.Center
