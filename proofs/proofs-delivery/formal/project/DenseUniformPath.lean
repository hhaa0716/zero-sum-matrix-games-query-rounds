import DenseUniformLaw
import DenseTrialPaths
import UniformTreePath

/-! One standard uniform seed instantiates the whole heterogeneous outer
stage atom, including its initial uniform survey. The sampler reveals each
new action from the already observed branch; the distribution of the input
seed depends on neither the matrix nor its answers. -/

namespace Paper01.Upper.DenseUniformPath

open MeasureTheory Paper01.InitialRows
open DenseStage DensePrefix DenseStageLaw DenseTrialOutcome DenseTrialPaths DenseUniformLaw
open scoped BigOperators
noncomputable section

variable {n K N k : ℕ} [NeZero n]

def surveyMix (n : ℕ) [NeZero n] : stdSimplex ℝ (Fin n) :=
  ⟨Paper01.RowSampling.uniformWeight (Fin n),fun _ => by
    unfold Paper01.RowSampling.uniformWeight; positivity, Paper01.RowSampling.uniform_total⟩

abbrev Seeds (T : ℕ) := unitInterval × (Fin T → UniformTriple.Seeds)
def seedLaw (T : ℕ) : Measure (Seeds T) :=
  (volume : Measure unitInterval).prod (Measure.pi fun _ : Fin T => UniformTriple.seedLaw)
instance (T : ℕ) : IsProbabilityMeasure (seedLaw T) := by unfold seedLaw; infer_instance

def drawPath (A : Matrix n) (v e a : ℝ) (z : Seeds (innerSteps e a)) :
    Path n K N k (innerSteps e a) :=
  let w := UniformBlocks.drawBlock K (surveyMix n) z.1
  let B := initialSet K n w
  (w, UniformTreePath.path (call A B v (e/16) (potentialDepth n)) write
    (innerSteps e a) 0 (base n N k) z.2)

theorem drawPath_atom (A : Matrix n) (v e a : ℝ) (w : Path n K N k (innerSteps e a)) :
    MeasurableSet {z | drawPath A v e a z = w} ∧
    (seedLaw (innerSteps e a)).real {z | drawPath A v e a z = w} = pathMass A v e a w := by
  let B := initialSet K n w.1
  let S := {u | UniformBlocks.drawBlock K (surveyMix n) u = w.1}
  let U := {τ | UniformTreePath.path (call A B v (e/16) (potentialDepth n)) write
    (innerSteps e a) 0 (base n N k) τ = w.2}
  have hS : MeasurableSet S := (UniformBlocks.drawBlock_spec K (surveyMix n)).1 (measurableSet_singleton w.1)
  have first : (volume : Measure unitInterval).real S = surveyWeight n K w.1 :=
    UniformTriple.block_atom (surveyMix n) w.1
  have hpath := UniformTreePath.path_law UniformTriple.seedLaw
    (kernel A B v (e/16) (potentialDepth n) (clippingExponent n a)) (call A B v (e/16) (potentialDepth n))
    write (fun t tape atom => measurable_draw A (branchRows A B tape v (e/16) (potentialDepth n) t)
      v (e/16) (potentialDepth n) (measurableSet_singleton atom))
    (fun t tape atom => draw_atom A (branchRows A B tape v (e/16) (potentialDepth n) t)
      tape v (e/16) (potentialDepth n) (clippingExponent n a) t atom)
    (innerSteps e a) 0 (base n N k) w.2
  have eq : {z | drawPath A v e a z = w} = S ×ˢ U := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_prod, drawPath, S, U, B, Prod.ext_iff]
    constructor
    · rintro ⟨h,ht⟩
      exact ⟨h, by simpa only [h] using ht⟩
    · rintro ⟨h,ht⟩
      exact ⟨h, by simpa only [h] using ht⟩
  rw [eq]
  refine ⟨hS.prod hpath.1, ?_⟩
  unfold seedLaw
  rw [measureReal_prod_prod, first]
  exact congrArg (surveyWeight n K w.1 * ·) hpath.2

/-- The same, dimension-independent type of outer seed serves all stage
sizes. Its expansion uses the stage length alone. -/
def expandStage (T : ℕ) : unitInterval → Seeds T :=
  (Measure.exists_measurable_map_eq (seedLaw T)).choose

def stage (A : Matrix n) (v e a : ℝ) (u : unitInterval) : Path n K N k (innerSteps e a) :=
  drawPath A v e a (expandStage (innerSteps e a) u)

theorem stage_atom (A : Matrix n) (v e a : ℝ) (w : Path n K N k (innerSteps e a)) :
    MeasurableSet {u | stage A v e a u = w} ∧
      (volume : Measure unitInterval).real {u | stage A v e a u = w} = pathMass A v e a w := by
  have h := drawPath_atom A v e a w
  have spec := (Measure.exists_measurable_map_eq (seedLaw (innerSteps e a))).choose_spec
  have m : Measurable (expandStage (innerSteps e a)) := spec.1
  have law : (volume : Measure unitInterval).map (expandStage (innerSteps e a)) =
      seedLaw (innerSteps e a) := spec.2
  refine ⟨m h.1, ?_⟩
  have he := h.2
  rw [←law, Measure.real, Measure.map_apply m h.1] at he
  exact he

#print axioms stage_atom

/-- A single complete decision with the independent survey, read-line LPs,
mark caps and fallback to a row certificate. The event is the actual bad
answer on the private seed, not a hypothesis about its frequency. -/
theorem stage_failure (A : Matrix n) (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (v e a ξ : ℝ) (he : 0 < e) (ha : 0 < a) (hξ : 0 < ξ) (hξ1 : ξ < 1)
    (entropy : (Paper01.DrawCounts.netSize n (e/16):ℝ)*Real.log n - Real.log ξ ≤ (K:ℝ)*((K:ℝ)/n))
    (hN : N = Paper01.DrawCounts.columnDraws n (Paper01.DrawCounts.netSize n (e/16))
      ((2:ℝ)^clippingExponent n a) (e/16) ξ)
    (budget : Real.log (2*(n:ℝ)/ξ) ≤ 2*((k+1:ℕ):ℝ)*(e/16)^2) :
    (volume : Measure unitInterval).real
      {u | ¬ DenseStageAnswer.Sound A v e
        (pathReply A v e a (stage (K := K) (N := N) (k := k) A v e a u))} ≤
      (1 + 3*(innerSteps e a:ℝ))*ξ := by
  classical
  let Bad := (Finset.univ : Finset (Path n K N k (innerSteps e a))).filter
    (fun w => ¬ DenseStageAnswer.Sound A v e (pathReply A v e a w))
  let E (w : Path n K N k (innerSteps e a)) := {u | stage A v e a u = w}
  have eq : {u | ¬DenseStageAnswer.Sound A v e
      (pathReply A v e a (stage (K := K) (N := N) (k := k) A v e a u))} =
      ⋃ w ∈ Bad, E w := by
    ext u
    simp [Bad,E]
  rw [eq]
  calc
    _ ≤ ∑ w ∈ Bad, (volume : Measure unitInterval).real (E w) :=
      measureReal_biUnion_finset_le _ _
    _ = ∑ w ∈ Bad, pathMass A v e a w :=
      Finset.sum_congr rfl fun w _ => (stage_atom A v e a w).2
    _ = _ := bad_mass_eq A v e a K N k
    _ ≤ _ := decision_failure A hA v e a ξ he ha hξ hξ1 K (base n N k) entropy hN budget

#print axioms stage_failure
end
end Paper01.Upper.DenseUniformPath
