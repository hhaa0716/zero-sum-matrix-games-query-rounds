import J5Terminal
namespace Review.Engine.Paired
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M K N T t b : ℕ} {s e q η H : ℝ}

open Filter
namespace Controller

theorem Interactive.enlarge [NeZero n] {β : Type} [Fintype β] {U : β → Team n}
    {p : β → ℝ} {q' e' : ℝ}
    (h : Interactive N T K U p H q e) (hq : q≤q') (he : e≤e') :
    Interactive N T K U p H q' e' := by
  obtain ⟨hp,law,hl,h⟩ := h
  refine ⟨hp,law,hl,?_⟩
  intro σ Γ _ μ hμ S
  obtain ⟨Q,out,g⟩ := h σ Γ μ hμ S
  refine ⟨Q,out,fun A => ⟨fun z d i => ?_,fun ha => ((g A).2 ha).trans he⟩⟩
  have r := (g A).1 z d i
  exact ⟨r.1,r.2.1.trans (add_le_add hq le_rfl),r.2.2⟩

/-- Both clauses of Lemma 5, including a uniform epsilon bound on the additive query cost. -/
theorem lemma5 {α ε : ℝ} (ha : 0<α) (ha' : α<1/2) (he : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ s : ℝ, (n:ℝ)^(-(1/2:ℝ)) ≤ s → s<1 →
      let T := time s
      let K := size n T
      let ν := (1/2-α)/2
      let H := (n:ℝ)^(1-ν)
      (∀ N : ℕ, 0<N → ∀ u : Team n, guarded u →
        Interactive N T K (fun _ : Unit => u) (fun _ => 1) (2*(n:ℝ))
          (4*(N:ℝ)*T*K+ε*n*T^2) ε) ∧
      ((n:ℝ)^(-α)≤s →
        (∀ f : Path n ⌈H⌉₊, guarded (team f) ∧ fit (limit n) (team f)) ∧
        Interactive (limit n) T K (team (n:=n) (m:=⌈H⌉₊)) (tuple ⌈H⌉₊ (pairProb n))
          H (12048*(n:ℝ)*T^2) ε) := by
  have lg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [lemma5a,lemma5b ha ha',lg.eventually (eventually_ge_atTop (4003/ε))]
    with n a b hn
  change 4003/ε ≤ log n at hn
  have lp : 0 < log n := lt_of_lt_of_le (by positivity) hn
  have bound : 4003/log n ≤ ε := (div_le_iff₀ lp).mpr (by linarith [(div_le_iff₀ he).mp hn])
  have c : 2048/log n ≤ ε :=
    (div_le_div_of_nonneg_right (by norm_num) lp.le).trans bound
  intro _ s hs hs1
  constructor
  · intro N hN u hu
    exact (a s hs hs1 N hN u hu).enlarge
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right c (Nat.cast_nonneg _)) (sq_nonneg _))) bound
  · intro g
    exact ⟨(b s g hs1).1,(b s g hs1).2.enlarge le_rfl bound⟩

#print axioms lemma5
#print axioms finish
end Controller
end
end Review.Engine.Paired