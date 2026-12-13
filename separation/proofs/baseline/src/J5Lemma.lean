import J5Costs
namespace Review.Engine.Paired
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M K N T t b : ℕ} {s e q η H : ℝ}

open Filter

theorem seed_fits {α : ℝ} (ha : 0 < α)
    (hn : 10 ≤ log n) (hn1 : 1≤(n:ℝ))
    (hl : 100000*log n ≤ (n:ℝ)^((1/2-α)/2)) :
    let H := (n:ℝ)^(1-(1/2-α)/2)
    0 < ⌈H⌉₊ ∧ 2*⌈H⌉₊ ≤ limit n := by
  let H := (n:ℝ)^(1-(1/2-α)/2)
  have np : 0 < (n:ℝ) := by linarith
  have lp : 0 < log (2*n:ℝ) := by
    rw [log_mul (by norm_num) np.ne']
    linarith [Real.log_two_gt_d9]
  have hp : 0 < H := by unfold H;positivity
  have h1 : 1 ≤ H := Real.one_le_rpow hn1 (by linarith)
  have bound : (⌈H⌉₊:ℝ) ≤ 2*H := by linarith [Nat.ceil_lt_add_one hp.le]
  have high : 4*log (2*n:ℝ) ≤ (n:ℝ)^((1/2-α)/2) := by
    rw [log_mul (by norm_num) np.ne']
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have eq : H * (n:ℝ)^((1/2-α)/2) = n := by
    unfold H
    rw [←rpow_add np,sub_add_cancel,rpow_one]
  refine ⟨Nat.ceil_pos.mpr hp,Nat.le_floor ?_⟩
  change ((2*⌈H⌉₊:ℕ):ℝ) ≤ (n:ℝ)/log (2*n:ℝ)
  rw [le_div_iff₀ lp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right bound lp.le,
    mul_le_mul_of_nonneg_left high hp.le,eq]

theorem initial_fit (f : Path n m) (hm : 2*m ≤ N) : fit N (team f) :=
  fun _ => (card_filter_le _ _).trans ((card f).trans hm)

theorem lemma5a :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ s : ℝ, (n:ℝ)^(-(1/2:ℝ)) ≤ s → s<1 →
      let T := time s
      let K := size n T
      ∀ N : ℕ, 0<N → ∀ u : Team n, guarded u →
        Service N T K u (allowance n T K N) (4003/log n) := by
  have lg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (2:ℕ),lg.eventually (eventually_ge_atTop (10:ℝ)),
    Matched.dominates (by norm_num : (0:ℝ)<1/80) (by norm_num : (0:ℝ)<100)] with n hn h0 hl
  intro _ s hs hs1 _ _ N hN u gu
  have h2 : 2≤(n:ℝ) := by exact_mod_cast hn
  have h1 : 1≤(n:ℝ) := by linarith
  obtain ⟨ht,hu,_,_⟩ := at_time h1 hs hs1
  have hk := (stage_length h0 ht).1
  exact service (actor h0 ht hl hu) hk h2 rfl N gu (cost_bound h0 h1 ht hl hu hN)
    ((le_add_of_nonneg_right (by positivity)).trans (error_bound h0 h1 ht hl hu))

theorem lemma5b {α : ℝ} (ha : 0<α) (ha' : α<1/2) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ s : ℝ, (n:ℝ)^(-α)≤s → s<1 →
      let T := time s
      let K := size n T
      let ν := (1/2-α)/2
      let H := (n:ℝ)^(1-ν)
      (∀ f : Path n ⌈H⌉₊, guarded (team f) ∧ fit (limit n) (team f)) ∧
      Seeded n (limit n) T K ⌈H⌉₊ H (12048*(n:ℝ)*T^2) (4003/log n) := by
  have lg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (2:ℕ),lg.eventually (eventually_ge_atTop (10:ℝ)),
    Matched.dominates (by norm_num : (0:ℝ)<1/80) (by norm_num : (0:ℝ)<100),
    Matched.dominates (by linarith : 0<(1/2-α)/2) (by norm_num : (0:ℝ)<100000),
    supply ha ha'] with n hn h0 hl hsmall src
  intro _ s hs hs1
  have h2 : 2≤(n:ℝ) := by exact_mod_cast hn
  have h1 : 1≤(n:ℝ) := by linarith
  obtain ⟨ht,hu,_,_⟩ := at_time h1 hs hs1
  have w := hu.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le h1 ha'.le) (by norm_num))
  obtain ⟨hp,hf⟩ := seed_fits ha h0 h1 hsmall
  have hk := (stage_length h0 ht).1
  exact ⟨fun f => ⟨retained hp f,initial_fit f hf⟩,
    seeded (actor h0 ht hl w) hk h2 rfl (limit n) (src s hs hs1).2.1
      ((cost_bound h0 h1 ht hl w (by omega)).trans (under_cap h0 h1 ht)) (error_bound h0 h1 ht hl w)⟩

#print axioms lemma5a
#print axioms lemma5b
end
end Review.Engine.Paired