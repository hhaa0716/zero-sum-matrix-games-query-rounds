import FrontStageRandom

/-! A frontier round uses two independent uniform coordinates. All probes
    may share the first and both empirical strategies may share the second.
    Only the second coordinate needs to be fresh after the probes are seen. -/
namespace Paper01.FrontRoundRandom

open Finset MeasureTheory Upper
open scoped Classical
noncomputable section

abbrev Seeds := unitInterval × unitInterval
def seedLaw : Measure Seeds := (volume : Measure unitInterval).prod volume
instance : IsProbabilityMeasure seedLaw := by unfold seedLaw; infer_instance

variable {P E : Type} [Fintype P] [Fintype E]

def draw (f : unitInterval → P) (g : P → unitInterval → E) (z : Seeds) : P × E :=
  (f z.1, g (f z.1) z.2)

omit [Fintype P] [Fintype E] in
theorem draw_fiber (f : unitInterval → P) (g : P → unitInterval → E)
    (mf : ∀ a, MeasurableSet {u | f u = a}) (mg : ∀ a b, MeasurableSet {u | g a u = b})
    (a : P × E) : MeasurableSet {z | draw f g z = a} := by
  have eq : {z | draw f g z = a} =
      ({u | f u = a.1} ×ˢ {v | g a.1 v = a.2}) := by
    ext z
    change (f z.1, g (f z.1) z.2) = a ↔ f z.1 = a.1 ∧ g a.1 z.2 = a.2
    cases a with
    | mk a b =>
      simp only [Prod.mk.injEq]
      exact ⟨fun h => ⟨h.1, h.1 ▸ h.2⟩,fun h => ⟨h.1, h.1.symm ▸ h.2⟩⟩
  rw [eq]
  exact (mf _).prod (mg _ _)

omit [Fintype E] in
theorem round_failure (f : unitInterval → P) (g : P → unitInterval → E)
    (mf : ∀ a, MeasurableSet {u | f u = a}) (C : P → Prop) (Q : P → E → Prop)
    {α β : ℝ} (first : (volume : Measure unitInterval).real {u | ¬C (f u)} ≤ α)
    (second : ∀ a, (volume : Measure unitInterval).real {v | ¬Q a (g a v)} ≤ β) :
    seedLaw.real {z | ¬(C (draw f g z).1 ∧ Q (draw f g z).1 (draw f g z).2)} ≤ α+β := by
  classical
  let ν := (volume : Measure unitInterval)
  let U := {u | ¬C (f u)} ×ˢ (Set.univ : Set unitInterval)
  let S := fun a => {u | f u = a} ×ˢ {v | ¬Q a (g a v)}
  have sub : {z | ¬(C (draw f g z).1 ∧ Q (draw f g z).1 (draw f g z).2)} ⊆
      U ∪ ⋃ a, S a := by
    intro z hz
    by_cases h : C (f z.1)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨f z.1, rfl, fun w => hz ⟨h,w⟩⟩)
    · exact Or.inl ⟨h,Set.mem_univ _⟩
  have total : ∑ a : P, ν.real {u | f u=a} = 1 := by
    have eq := sum_measureReal_preimage_singleton (μ:=ν) (f:=f) (univ : Finset P) (fun a _ => mf a)
    change ∑ a : P, ν.real (f ⁻¹' ({a}:Set P)) = 1
    simpa [ν] using eq
  have hU : seedLaw.real U ≤ α := by simpa [U,seedLaw,measureReal_prod_prod] using first
  have hS : seedLaw.real (⋃ a, S a) ≤ β := by
    calc
      _ ≤ ∑ a, seedLaw.real (S a) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ a, ν.real {u | f u = a} * β := by
        apply sum_le_sum
        intro a _
        exact (measureReal_prod_prod ..).le.trans
          (mul_le_mul_of_nonneg_left (second a) measureReal_nonneg)
      _ = β := by rw [← sum_mul,total,one_mul]
  exact (measureReal_mono sub).trans ((measureReal_union_le _ _).trans (add_le_add hU hS))

variable {Z X O : Type} [MeasurableSpace Z] [Fintype O]

/-- Instantiate a finite adaptive execution from actual atom preimages. This
    does not require independence between correlated outputs of a round. -/
theorem run_success (μ : Measure Z) [IsProbabilityMeasure μ]
    (sample : ℕ → X → Z → O) (step : ℕ → X → O → X)
    (meas : ∀ t x a, MeasurableSet {z | sample t x z = a})
    (ok : ℕ → X → O → Prop) (inv : ℕ → X → Prop) (win : X → Prop) (T : ℕ) (ξ : ℕ → ℝ)
    (hξ : ∀ t<T, 0≤ξ t)
    (failure : ∀ t<T, ∀ x, inv t x → μ.real {z | ¬ok t x (sample t x z)} ≤ ξ t)
    (advance : ∀ t<T, ∀ x, inv t x → ∀ a, ok t x a → inv (t+1) (step t x a))
    (terminal : ∀ x, inv T x → win x) (x₀ : X) (start : inv 0 x₀) :
    1 - ∑ t ∈ range T, ξ t ≤ (Measure.pi (fun _ : Fin T => μ)).real
      {z | win (VaryingSeed.run (S:=fun _=>O) sample step T 0 x₀ z)} := by
  classical
  let w := fun t x a => μ.real {z | sample t x z = a}
  have norm (t : ℕ) (x : X) : ∑ a, w t x a = 1 := by
    have eq := sum_measureReal_preimage_singleton (μ:=μ) (f:=sample t x) (univ : Finset O)
      (fun a _ => meas t x a)
    change ∑ a : O, μ.real ((sample t x) ⁻¹' ({a}:Set O)) = 1
    simpa using eq
  have bad := VaryingSeed.event_law (S:=fun _=>O) μ w sample step (fun x => ¬win x)
    meas (fun _ _ _ => rfl) T 0 x₀
  have bound : (Measure.pi (fun _ : Fin T => μ)).real
      {z | ¬win (VaryingSeed.run (S:=fun _=>O) sample step T 0 x₀ z)} ≤ ∑ t ∈ range T, ξ t := by
    apply bad.2.le.trans
    apply VaryingTree.first_failure w step (fun _ _ _ => measureReal_nonneg) norm inv _ T ξ hξ
    · intro t ht x hx
      let B := univ.filter (fun a => ¬ok t x a)
      have sub : univ.filter (fun a => ¬inv (t+1) (step t x a)) ⊆ B := by
        intro a ha
        exact mem_filter.mpr ⟨mem_univ _, fun hg => (mem_filter.mp ha).2 (advance t ht x hx a hg)⟩
      apply (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => measureReal_nonneg)).trans
      have eq := sum_measureReal_preimage_singleton (μ:=μ) (f:=sample t x) B (fun a _ => meas t x a)
      have hB : (sample t x) ⁻¹' (B : Set O) = {z | ¬ok t x (sample t x z)} := by ext; simp [B]
      exact eq.le.trans (hB ▸ failure t ht x hx)
    · exact fun x hx => not_not_intro (terminal x hx)
    · exact start
  have e : {z | win (VaryingSeed.run (S:=fun _=>O) sample step T 0 x₀ z)} =
      {z | ¬win (VaryingSeed.run (S:=fun _=>O) sample step T 0 x₀ z)}ᶜ := by ext; simp
  rw [e,measureReal_compl bad.1,probReal_univ]
  linarith

end
end Paper01.FrontRoundRandom
