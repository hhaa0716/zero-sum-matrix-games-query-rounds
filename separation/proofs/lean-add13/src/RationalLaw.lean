import RatioTheorem8

/-! Rational replacement of a finite tape without any loss in a rational
success threshold. All tight events are kept tight by Q-linearity. -/
namespace Review.Manuscript.FiniteLaw
open Filter Topology Module Finset
open scoped Classical
noncomputable section

theorem projections :
    ∃ L : ℕ → ℝ →ₗ[ℚ] ℚ, ∀ x : ℝ, Tendsto (fun k => (L k x:ℝ)) atTop (𝓝 x) := by
  let b := Basis.ofVectorSpace ℚ ℝ
  have h (x : ℝ) : ∃ v : ℕ → ℚ, Tendsto (fun k => (v k:ℝ)) atTop (𝓝 x) := by
    have mem : x ∈ closure (Set.range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast x
    obtain ⟨z,hz,lim⟩ := mem_closure_iff_seq_limit.mp mem
    choose v hv using hz
    exact ⟨v,by simp only [hv]; exact lim⟩
  choose v hv using h
  refine ⟨fun k => b.constr ℚ (fun i => v (b i) k),fun x => ?_⟩
  have e : (b.constr ℚ (fun i => b i)) x = x := by
    exact DFunLike.congr_fun (b.constr_self ℚ (LinearMap.id : ℝ →ₗ[ℚ] ℝ)) x
  refine Tendsto.congr' (f₁:=fun k =>
    ∑ i ∈ (b.repr x).support, ((b.repr x i:ℚ):ℝ) * (v (b i) k:ℝ)) ?_ ?_
  · filter_upwards with k
    simp [Basis.constr_apply,Finsupp.sum]
  have w := tendsto_finsetSum (b.repr x).support
    (fun i _ => (hv (b i)).const_mul ((b.repr x i:ℚ):ℝ))
  rw [Basis.constr_apply,Finsupp.sum] at e
  simp only [Rat.smul_def] at e
  rwa [e] at w

theorem preserve {Ω : Type} [Fintype Ω] (p : Ω → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (a : ℚ) :
    ∃ q : Ω → ℚ, (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧
      ∀ S : Finset Ω, (a:ℝ) ≤ ∑ i ∈ S, p i → a ≤ ∑ i ∈ S, q i := by
  obtain ⟨L,hL⟩ := projections
  have pos (x : ℝ) (h : 0 < x) : ∀ᶠ k in atTop, 0 < L k x := by
    filter_upwards [(hL x).eventually (lt_mem_nhds h)] with k hk
    exact_mod_cast hk
  have nn (x : ℝ) : ∀ᶠ k in atTop, 0 ≤ x → 0 ≤ L k x := by
    by_cases h : 0 < x
    · filter_upwards [pos x h] with k hk
      exact fun _ => hk.le
    filter_upwards with k h0
    rw [le_antisymm (le_of_not_gt h) h0,map_zero]
  obtain ⟨k,hk,hp',hg⟩ := ((pos 1 zero_lt_one).and
    ((eventually_all.mpr (fun i => nn (p i))).and
      (eventually_all.mpr (fun S : Finset Ω => nn ((∑ i ∈ S, p i) - a))))).exists
  refine ⟨fun i => L k (p i)/L k 1,fun i => div_nonneg (hp' i (hp i)) hk.le,?_,?_⟩
  · rw [←sum_div,←map_sum,hs,div_self hk.ne']
  intro S hS
  have g := hg S (sub_nonneg.mpr hS)
  have ea : L k (a:ℝ) = a * L k 1 := by
    simpa [Rat.smul_def] using (L k).map_smul a (1:ℝ)
  rw [map_sub,ea,sub_nonneg] at g
  rwa [←sum_div,←map_sum,le_div_iff₀ hk]

#print axioms projections
#print axioms preserve
end
end Review.Manuscript.FiniteLaw
