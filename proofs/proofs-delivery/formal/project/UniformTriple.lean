import UniformBlocks

/-! The first sample in a dense step chooses columns. Only after that
sample is known do the other two components draw from the resulting
strategies. No unresolved branch of the column sample is evaluated. -/

namespace Paper01.Upper.UniformTriple

open MeasureTheory ProbabilityTheory UniformBlocks Paper01.SamplingHit
open scoped BigOperators
noncomputable section

abbrev Seeds := unitInterval × unitInterval × unitInterval
def seedLaw : Measure Seeds :=
  (volume : Measure unitInterval).prod ((volume : Measure unitInterval).prod volume)
instance : IsProbabilityMeasure seedLaw := by unfold seedLaw; infer_instance

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
  [MeasurableSpace I] [MeasurableSpace J] [MeasurableSingletonClass I]
  [MeasurableSingletonClass J] [StandardBorelSpace I] [StandardBorelSpace J]

abbrev Atom (I J : Type*) (N k : ℕ) :=
  (Fin N → J) × (Fin k → I) × (Fin k → J)

def sample {N k : ℕ} (p : stdSimplex ℝ J)
    (x : (Fin N → J) → stdSimplex ℝ I) (y : (Fin N → J) → stdSimplex ℝ J)
    (u : Seeds) : Atom I J N k :=
  let w := drawBlock N p u.1
  (w, drawBlock k (x w) u.2.1, drawBlock k (y w) u.2.2)

theorem block_atom {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [StandardBorelSpace A]
    {k : ℕ} (p : stdSimplex ℝ A) (w : Fin k → A) :
    (volume : Measure unitInterval).real {u | drawBlock k p u = w} = drawWeight p.val w := by
  classical
  change (volume : Measure unitInterval).real (drawBlock k p ⁻¹' {w}) = _
  simpa using block_event p ({w} : Finset _)

omit [MeasurableSingletonClass I] [MeasurableSingletonClass J] in
theorem fiber {N k : ℕ} (p : stdSimplex ℝ J)
    (x : (Fin N → J) → stdSimplex ℝ I) (y : (Fin N → J) → stdSimplex ℝ J)
    (a : Atom I J N k) :
    {u | sample p x y u = a} =
      {u | drawBlock N p u = a.1} ×ˢ
        ({u | drawBlock k (x a.1) u = a.2.1} ×ˢ {u | drawBlock k (y a.1) u = a.2.2}) := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_prod, sample, Prod.ext_iff]
    constructor
    · rintro ⟨h,heq⟩
      exact ⟨h, by simpa only [h] using heq⟩
    · rintro ⟨h,heq⟩
      exact ⟨h, by simpa only [h] using heq⟩

theorem measurable_sample {N k : ℕ} (p : stdSimplex ℝ J)
    (x : (Fin N → J) → stdSimplex ℝ I) (y : (Fin N → J) → stdSimplex ℝ J) :
    Measurable (sample (k := k) p x y) := by
  apply measurable_to_countable'
  intro a
  change MeasurableSet {u | sample p x y u = a}
  rw [fiber]
  exact ((drawBlock_spec N p).1 (measurableSet_singleton a.1)).prod
    (((drawBlock_spec k (x a.1)).1 (measurableSet_singleton a.2.1)).prod
      ((drawBlock_spec k (y a.1)).1 (measurableSet_singleton a.2.2)))

theorem atom_law {N k : ℕ} (p : stdSimplex ℝ J)
    (x : (Fin N → J) → stdSimplex ℝ I) (y : (Fin N → J) → stdSimplex ℝ J)
    (a : Atom I J N k) :
    seedLaw.real {u | sample p x y u = a} =
      drawWeight p.val a.1 * (drawWeight (x a.1).val a.2.1 * drawWeight (y a.1).val a.2.2) := by
  rw [fiber, seedLaw, measureReal_prod_prod, measureReal_prod_prod, block_atom, block_atom, block_atom]

#print axioms atom_law

end
end Paper01.Upper.UniformTriple
