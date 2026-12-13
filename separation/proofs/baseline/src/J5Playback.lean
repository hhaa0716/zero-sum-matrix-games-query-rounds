import J5Interactive
namespace Review.Engine.Paired
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M K N T t b : ℕ} {s e q η H : ℝ}

open Filter
namespace Controller
theorem lemma5a :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ s : ℝ, (n:ℝ)^(-(1/2:ℝ)) ≤ s → s<1 →
      let T := time s
      let K := size n T
      ∀ N : ℕ, 0<N → ∀ u : Team n, guarded u →
        Interactive N T K (fun _ : Unit => u) (fun _ => 1) (2*(n:ℝ)) (allowance n T K N) (4003/log n) := by
  have lg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (2:ℕ),lg.eventually (eventually_ge_atTop (10:ℝ)),
    Matched.dominates (by norm_num : (0:ℝ)<1/80) (by norm_num : (0:ℝ)<100)] with n hn h0 hl
  intro _ s hs hs1 _ _ N hN u gu
  have h2 : 2≤(n:ℝ) := by exact_mod_cast hn
  have h1 : 1≤(n:ℝ) := by linarith
  obtain ⟨ht,hu,_,_⟩ := at_time h1 hs hs1
  have hk := (stage_length h0 ht).1
  refine interactive (actor h0 ht hl hu) hk h2 rfl _ _ ⟨fun _ => zero_le_one,by simp⟩
    (fun _ => gu) ?_ (cost_bound h0 h1 ht hl hu hN) (error_bound h0 h1 ht hl hu)
  intro A
  have ok : Cover (time s) (size n (time s)) (2*(n:ℝ)) A u := by
    intro t ht f _
    apply (Nat.cast_le.mpr (card_le_univ _)).trans
    simp [Label]
  simp only [mark,ok,not_true_eq_false,if_false,E,mul_zero,sum_const_zero]
  positivity

theorem lemma5b {α : ℝ} (ha : 0<α) (ha' : α<1/2) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ s : ℝ, (n:ℝ)^(-α)≤s → s<1 →
      let T := time s
      let K := size n T
      let ν := (1/2-α)/2
      let H := (n:ℝ)^(1-ν)
      (∀ f : Path n ⌈H⌉₊, guarded (team f) ∧ fit (limit n) (team f)) ∧
      Interactive (limit n) T K (team (n:=n) (m:=⌈H⌉₊)) (tuple ⌈H⌉₊ (pairProb n)) H (12048*(n:ℝ)*T^2) (4003/log n) := by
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
    interactive (actor h0 ht hl w) hk h2 rfl _ _ (iid_prob prob _) (retained hp)
      (src s hs hs1).2.1.2.1
      ((cost_bound h0 h1 ht hl w (by omega)).trans (under_cap h0 h1 ht)) (error_bound h0 h1 ht hl w)⟩


#print axioms lemma5a
#print axioms lemma5b
end Controller
end
end Review.Engine.Paired