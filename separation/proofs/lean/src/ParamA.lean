import RateScaleBase
import PriSize

namespace Matched.Center
open Real Filter
noncomputable section

/-- The fourth-root range makes even the rescaled Chebyshev radius small. -/
private theorem short_param {n : ℕ} {s : ℝ} (pn : 0 < (n:ℝ)) (hs : 0 < s)
    (small : (n*s^2)^2 ≤ (n:ℝ))
    (dom : 32*rK*log n ≤ (n:ℝ)^((1:ℝ)/4)) (hl : 1 ≤ log n)
    (hd : 1 ≤ log (2+n*s^2)) :
    rK * relU n s * s ≤ 1/8 := by
  have hk : 0 < rK := by unfold rK; positivity
  let a := (n:ℝ)^((1:ℝ)/4)
  have e : a^4 = (n:ℝ) := by
    unfold a
    rw [←rpow_mul_natCast pn.le]
    norm_num
  have b : (a*s)^4 ≤ 1 := by
    rw [mul_pow,e]
    apply le_of_mul_le_mul_left _ pn
    linarith only [small]
  have c : a*s ≤ 1 := by
    nlinarith only [b,sq_nonneg ((a*s)^2-1),sq_nonneg (a*s-1)]
  have h : relU n s ≤ 4 * log n := div_le_self (by linarith) hd
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hk.le) hs.le).trans ?_
  linarith only [c,mul_le_mul_of_nonneg_right dom hs.le]

theorem paramA : ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, 0 < s → s < 1 →
    wideCut ≤ n*s^2 → (n*s^2)^2 ≤ (n:ℝ) →
    let D := log (2+n*s^2)
    let θ := 1000000*D/(n*s^2)
    let r := rK * relU n s * s
    let H := threshold n s
    let L := ⌈40*log n⌉₊
    10^6 ≤ D ∧ D ≤ (L:ℝ) ∧ 1000 ≤ L ∧ θ ≤ exp (-D/10) ∧
    Scale θ r ∧ exp 12000 * L / D * s ≤ r ∧ 16*s ≤ r ∧ 0 < H := by
  have hk : 0 < rK := by unfold rK; positivity
  filter_upwards [largeN,Matched.dominates (by norm_num : (0:ℝ)<1/4)
    (show 0 < 32*rK by positivity)] with n big dom
  obtain ⟨hn,hl,_⟩ := big
  have pn : 0 < (n:ℝ) := by linarith
  intro s hs hs1 wide small
  let D := log (2+n*s^2)
  let θ := 1000000*D/(n*s^2)
  let L := ⌈40*log n⌉₊
  unfold wideCut at wide
  have hx : 10^16 ≤ (n:ℝ)*s^2 := by linarith only [wide,exp_pos ((10:ℝ)^6)]
  obtain ⟨hd,pt,sm,_⟩ := markOK hx (rfl : D = _) (rfl : θ = _)
  have pd : 0 < D := by linarith
  have hbig : 10^6 ≤ D := by
    unfold D
    rw [le_log_iff_exp_le (by positivity)]
    linarith only [wide]
  have dl : D ≤ 4*log n := by
    have e : 2+n*s^2 ≤ (n:ℝ)^2 := by
      nlinarith only [hn,sq_nonneg ((n:ℝ)-1),
        mul_le_of_le_one_right pn.le (show s^2 ≤ 1 by nlinarith)]
    have z := log_le_log (by positivity) e
    rw [log_pow] at z
    norm_num at z
    unfold D
    linarith only [hl,z]
  have hu : 1 ≤ relU n s := (one_le_div pd).mpr dl
  have pu : 0 < relU n s := by linarith
  have hL : 40*log n ≤ (L:ℝ) := Nat.le_ceil _
  have hL' : (L:ℝ) < 40*log n+1 := Nat.ceil_lt_add_one (by linarith)
  have hsize : 1000 ≤ L := by
    exact_mod_cast (show (1000:ℝ) ≤ L by linarith only [hL,hl,dl,hbig])
  refine ⟨hbig,by linarith only [hL,hl,dl],hsize,
    Pri.scalar (by positivity) rfl hbig,⟨pt,sm,by positivity,
      short_param pn hs small dom hl hd⟩,?_,?_,?_⟩
  · apply mul_le_mul_of_nonneg_right _ hs.le
    change exp 12000 * L / D ≤ 100 * exp 12000 * (4*log n/D)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by
      linarith only [mul_le_mul_of_nonneg_left
        (show (L:ℝ) ≤ 400 * log n by linarith only [hL',hl]) (exp_pos 12000).le]) pd.le
  · have h16 : 16 ≤ rK := by unfold rK; linarith only [add_one_le_exp 12000]
    exact mul_le_mul_of_nonneg_right (h16.trans (le_mul_of_one_le_right hk.le hu)) hs.le
  · unfold threshold
    positivity

#print axioms paramA
end
end Matched.Center
