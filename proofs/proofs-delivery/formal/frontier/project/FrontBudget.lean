import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! Polynomially separated query exponents on the block dimensions `P*m^L`. -/
namespace Paper01.FrontBudget
open Filter
open scoped Topology

/-- The dimension grows with the precision and the budget exponent fixed. -/
def ExponentBudget (a : ℝ) (q : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, q n ≤ (n : ℝ) ^ (1 + a + δ)

private theorem dim_grows (P L : ℕ) (hP : 0 < P) (hL : 0 < L) :
    Tendsto (fun m : ℕ => P*m^L) atTop atTop := by
  apply tendsto_atTop_mono (g := fun m : ℕ => P*m^L) _ tendsto_id
  intro m
  exact (Nat.le_self_pow hL.ne' m).trans (by simpa using Nat.mul_le_mul_right (m^L) hP)

private theorem envelope (P L : ℕ) (hP : 0 < P) (hL : 0 < L)
    (a : ℝ) (ha : a < 1/(L:ℝ)) (q : ℕ → ℝ) (hq : ExponentBudget a q)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∃ u : ℝ, q (P*m^L) ≤ u ∧ 0 ≤ u ∧
      (12*u + 1) * (2/((m:ℝ)^L*m)) < ε := by
  let δ := (1/(L:ℝ)-a)/2
  let b := 1+a+δ
  have hLr : (0:ℝ) < L := by exact_mod_cast hL
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hb : (L:ℝ)*b < (L:ℝ)+1 := by
    have := (lt_div_iff₀ hLr).mp ha
    dsimp [b,δ]
    field_simp
    nlinarith [mul_lt_mul_of_pos_right this hLr]
  have first : Tendsto (fun m : ℕ => (m:ℝ)^(-((L:ℝ)+1-(L:ℝ)*b)))
      atTop (𝓝 0) := (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have second : Tendsto (fun m : ℕ => (m:ℝ)^(-((L:ℝ)+1))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  have lim : Tendsto (fun m : ℕ => 24*(P:ℝ)^b * (m:ℝ)^(-((L:ℝ)+1-(L:ℝ)*b))
      + 2*(m:ℝ)^(-((L:ℝ)+1))) atTop (𝓝 0) := by
    simpa using (first.const_mul (24*(P:ℝ)^b)).add (second.const_mul 2)
  filter_upwards [(dim_grows P L hP hL).eventually (hq δ hδ),
    lim.eventually (gt_mem_nhds hε), eventually_ge_atTop 1] with m hm close hm1
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  refine ⟨(↑(P*m^L):ℝ)^b, hm, Real.rpow_nonneg (by positivity) _, ?_⟩
  have cast : (↑(P*m^L):ℝ)^b = (P:ℝ)^b * (m:ℝ)^((L:ℝ)*b) := by
    rw [Nat.cast_mul, Nat.cast_pow, Real.mul_rpow (by positivity) (by positivity),
      Real.rpow_natCast_mul hm0.le]
  have den : (m:ℝ)^((L:ℝ)+1) = (m:ℝ)^L*m := by
    rw [Real.rpow_add hm0, Real.rpow_natCast, Real.rpow_one]
  have er : -((L:ℝ)+1-(L:ℝ)*b) = (L:ℝ)*b-((L:ℝ)+1) := by ring
  change 24*(P:ℝ)^b * (m:ℝ)^(-((L:ℝ)+1-(L:ℝ)*b)) + 2*(m:ℝ)^(-((L:ℝ)+1)) < ε at close
  rw [er, Real.rpow_sub hm0, Real.rpow_neg hm0.le, den] at close
  rw [cast]
  convert close using 1
  ring

theorem eventual_cost (P L : ℕ) (hP : 0<P) (hL : 0<L)
    (a : ℝ) (ha : a<1/(L:ℝ)) (q : ℕ→ℝ) (hq : ExponentBudget a q)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ m : ℕ in atTop, (12*q (P*m^L)+1) * (2/((m:ℝ)^L*m)) < ε := by
  filter_upwards [envelope P L hP hL a ha q hq ε hε] with m hm
  obtain ⟨u, hq', _, hu⟩ := hm
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hq']) (by positivity)) hu

theorem eventual_collision (P L : ℕ) (hP : 0<P) (hL : 0<L)
    (a : ℝ) (ha : a<1/(L:ℝ)) (q : ℕ→ℝ) (hq : ExponentBudget a q)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ m : ℕ in atTop, 2*(⌈12*q (P*m^L)⌉₊:ℝ)/((m:ℝ)^L*m) < ε := by
  filter_upwards [envelope P L hP hL a ha q hq ε hε] with m hm
  obtain ⟨u, hq', hu0, hu⟩ := hm
  have h : (⌈12*q (P*m^L)⌉₊:ℝ) ≤ (⌈12*u⌉₊:ℕ) := by
    exact_mod_cast Nat.ceil_mono (mul_le_mul_of_nonneg_left hq' (by norm_num : (0:ℝ)≤12))
  have hc := h.trans (Nat.ceil_lt_add_one (by positivity : (0:ℝ)≤12*u)).le
  calc
    _ = (⌈12*q (P*m^L)⌉₊:ℝ) * (2/((m:ℝ)^L*m)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
    _ < _ := hu

theorem eventual_mass (L:ℕ) (hL:0<L) (c ε:ℝ) (_hc:0<c) (hε:0<ε) :
    ∀ᶠ m : ℕ in atTop, 1/((m:ℝ)^L*c) < ε := by
  have hLr : (0:ℝ) < L := by exact_mod_cast hL
  have h : Tendsto (fun m : ℕ => (m:ℝ)^(-(L:ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hLr).comp tendsto_natCast_atTop_atTop
  have h' : Tendsto (fun m : ℕ => (m:ℝ)^(-(L:ℝ))/c) atTop (𝓝 0) := by
    simpa using h.div_const c
  filter_upwards [h'.eventually (gt_mem_nhds hε)] with m hm
  change (m:ℝ)^(-(L:ℝ))/c < ε at hm
  simpa [Real.rpow_neg (Nat.cast_nonneg m), Real.rpow_natCast, div_eq_mul_inv, mul_comm] using hm

end Paper01.FrontBudget
