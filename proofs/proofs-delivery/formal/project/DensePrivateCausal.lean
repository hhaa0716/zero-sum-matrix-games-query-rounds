import DensePairCausal
import DenseSeedSlot
import DenseUniformPath

/-! Indistinguishability for the private seed used by the dense algorithm.
The sample addresses for the two inputs can differ after an early exit.
Only agreement on the batches that were issued on the first input is needed.
-/
namespace Paper01.Upper.DensePrivateCausal
open Finset DenseStage DensePrefix DenseStageAnswer DenseStageCausality DenseBasicTrace
open DenseUniformPath DenseUniformLaw DenseTrialPaths DenseTrialOutcome DensePairCausal
open Paper01.InitialRows
open scoped Classical
noncomputable section

variable {n N k : ℕ} [NeZero n]

def seedTape (A : Matrix n) (B : Set (Fin n)) (v δ : ℝ) (L T : ℕ)
    (h : Tape n N k) (z : Fin T → UniformTriple.Seeds) : Tape n N k :=
  UniformTree.run (call A B v δ L) write T 0 h z

private theorem seedTape_laws (A A' : Matrix n) (B : Set (Fin n)) (v δ : ℝ) (L T : ℕ)
    (h : Tape n N k) (z : Fin T → UniformTriple.Seeds) :
    DensePairStep.Laws A A' B (seedTape A B v δ L T h z) (seedTape A' B v δ L T h z) v δ L T := by
  let p := seedTape A B v δ L T h z
  let p' := seedTape A' B v δ L T h z
  intro t ht hist known
  let r : Fin T := ⟨t,ht⟩
  let I := branchRows A B p v δ L t
  have e₁ : DenseSeedSlot.slot p t = draw A I v δ L (z r) :=
    DenseSeedSlot.slot_at A B v δ L (fun I => draw A I v δ L) T h z r
  have e₂ : DenseSeedSlot.slot p' t = draw A' I v δ L (z r) := by
    have temp := DenseSeedSlot.slot_at A' B v δ L (fun I => draw A' I v δ L) T h z r
    change DenseSeedSlot.slot p' t = draw A' (branchRows A' B p' v δ L t) v δ L (z r) at temp
    rw [←hist] at temp
    exact temp
  have one : DenseStateKernel.firstLaw A I v L = DenseStateKernel.firstLaw A' I v L :=
    DenseStateKernel.firstLaw_agrees A A' I v L (fun i hi => funext (known i hi))
  have hc : p.covered t = UniformBlocks.drawBlock N (DenseStateKernel.firstLaw A I v L) (z r).1 :=
    congrArg Prod.fst e₁
  have hc' : p'.covered t = UniformBlocks.drawBlock N (DenseStateKernel.firstLaw A' I v L) (z r).1 :=
    congrArg Prod.fst e₂
  refine ⟨hc.trans ((congrArg (fun law => UniformBlocks.drawBlock N law (z r).1) one).trans hc'.symm),?_⟩
  intro readCover
  have same := draw_observed (N := N) (k := k) A A' I v δ L (z r) (by
    intro i j hij
    rcases hij with hi | ⟨u,hu⟩
    · exact known i hi j
    · apply readCover i j
      exact mem_product.mpr ⟨mem_univ _, mem_image.mpr
        ⟨u,mem_univ _,(congrFun hc u).trans hu⟩⟩)
  have eq := e₁.trans (same.trans e₂.symm)
  exact ⟨congrArg (fun x => x.2.1) eq, congrArg (fun x => x.2.2) eq⟩

/-- The capped algorithm's answer and its actual ordered list of batches
for one private seed. This is the same sample as the stage probability law. -/
def stageExec (K N k : ℕ) (A : Matrix n) (v e a : ℝ) (u : unitInterval) :=
  let p := DenseUniformPath.stage (K := K) (N := N) (k := k) A v e a u
  let h := TrialPaths.leaf write 0 (base n N k) p.2
  execute A p.1 h v (e/16) (potentialDepth n) (innerSteps e a)

omit [NeZero n] in
private theorem execute_coupled {K : ℕ} (A A' : Matrix n) (w : Fin K → Fin n)
    (h h' : Tape n N k) (v δ : ℝ) (L T : ℕ)
    (laws : DensePairStep.Laws A A' (initialSet K n w) h h' v δ L T) :
    Coupled A A' (execute A w h v δ L T) (execute A' w h' v δ L T) := by
  let B := initialSet K n w
  let qs := rows (readRows K n w)
  change Coupled A A'
    (prepend qs (instrument A B h v δ L K T 0))
    (prepend qs (instrument A' B h' v δ L K T 0))
  apply cons_coupled qs (instrument A B h v δ L K T 0)
    (instrument A' B h' v δ L K T 0)
  intro hs
  apply instrument_coupled B h h' v δ L K T T 0 laws (by omega) rfl
  · intro i hi j
    exact hs i j (mem_product.mpr ⟨hi,mem_univ _⟩)
  · intro u hu
    exact (Nat.not_lt_zero _ hu).elim

private theorem stage_coupled (K N k : ℕ) (A A' : Matrix n) (v e a : ℝ) (u : unitInterval) :
    Coupled A A' (stageExec K N k A v e a u) (stageExec K N k A' v e a u) := by
  let T := innerSteps e a
  let z := expandStage T u
  let w := UniformBlocks.drawBlock K (surveyMix n) z.1
  let B := initialSet K n w
  let h := seedTape A B v (e/16) (potentialDepth n) T (base n N k) z.2
  let h' := seedTape A' B v (e/16) (potentialDepth n) T (base n N k) z.2
  have converted (M : Matrix n) : stageExec K N k M v e a u =
      execute M w (seedTape M B v (e/16) (potentialDepth n) T (base n N k) z.2)
        v (e/16) (potentialDepth n) T := by
    change execute M w (TrialPaths.leaf write 0 (base n N k)
      (UniformTreePath.path (call M B v (e/16) (potentialDepth n)) write T 0
        (base n N k) z.2)) v (e/16) (potentialDepth n) T = _
    rw [UniformTreePath.leaf_path]
    rfl
  rw [converted A, converted A']
  exact execute_coupled A A' w h h' v (e/16) (potentialDepth n) T
    (seedTape_laws A A' B v (e/16) (potentialDepth n) T (base n N k) z.2)

theorem stage_same (K N k : ℕ) (A A' : Matrix n) (v e a : ℝ) (u : unitInterval)
    (obs : ReadAgree A A' (stageExec K N k A v e a u).2) :
    stageExec K N k A v e a u = stageExec K N k A' v e a u :=
  (stage_coupled K N k A A' v e a u).all obs

theorem stage_next (K N k : ℕ) (A A' : Matrix n) (v e a : ℝ) (u : unitInterval)
    (p : ℕ) (obs : ReadAgree A A' ((stageExec K N k A v e a u).2.take p)) :
    ((stageExec K N k A v e a u).2.take (p+1)) =
      ((stageExec K N k A' v e a u).2.take (p+1)) :=
  (stage_coupled K N k A A' v e a u).next p obs

#print axioms stage_same
#print axioms stage_next
end
end Paper01.Upper.DensePrivateCausal
