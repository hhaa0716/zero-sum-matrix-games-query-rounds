import IntervalQueryProtocol
import OriginalStageCost

/-! Theorem 2, public entry-oracle statement: a single deterministic rule for
all promised matrices of a given dimension and degree, with no baseline
witness supplied to either the rule or the history-only output function. -/
namespace Paper01.Upper.OriginalQueryUpper

open Finset Paper01.Adaptive StageBudget IntervalSolver IntervalQueryProtocol
open scoped Classical
noncomputable section

private theorem length_eq (i : ℕ) :
    OriginalStageProtocol.length (tolerance i) = trialBatches 2 2 4 i := by
  simp only [OriginalStageProtocol.length, SparseProtocol.stageLength, SparseProtocol.steps, trialBatches]
  omega

/-- Finite, positive dimensions; any real hidden decomposition is allowed.
The batch cap depends only on the target precision in the displayed bound.
The returned value has the sharper error s/2. -/
theorem sparse_query_upper {n : ℕ} (hn : 0 < n) (d : ℕ) (hd : 1 ≤ d) (s : ℝ)
    (hs : 0 < s) (hs1 : s < 1) :
    let _ : NeZero n := ⟨hn.ne'⟩
    ∃ (T : ℕ) (rule : Rule (Fin n × Fin n) ℚ)
      (row col : Transcript (Fin n × Fin n) ℚ → Mix (Fin n))
      (estimate : Transcript (Fin n × Fin n) ℚ → ℝ),
      (T:ℝ) ≤ SparseOuter.roundsBound s ∧
      ∀ (A : Baseline.Matrix n), Baseline.RealSparse A d →
        let tr := run rule (fun _ cell => A cell.1 cell.2) T
        let Ar := fun i j => (A i j : ℝ)
        fullGap Ar (row tr) (col tr) ≤ s ∧ |estimate tr - gameValue Ar| ≤ s/2 ∧
          (queryCount tr : ℝ) ≤ min ((n:ℝ)^2) (SparseOuter.entriesBound n d s) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let x : Mix (Fin n) := ⟨Pi.single (SparseInput.ref (n := n)) 1, single_mem_stdSimplex ℝ _⟩
  let ok (A : B n) := Nonempty (Baseline.RealSparse (fun i j => A (i,j)) d)
  let P (i : ℕ) (st : S n) := OriginalStageProtocol.plan (n := n) d (midpoint st) (tolerance i)
  let ans (i : ℕ) (st : S n) := OriginalStageProtocol.answer (n := n) d (midpoint st) (tolerance i)
  have unit : ∀ A, ok A → ∀ i j, Aof A i j ∈ Set.Icc 0 1 := by
    rintro A ⟨p⟩ i j
    change 0 ≤ (A (i,j) : ℝ) ∧ (A (i,j) : ℝ) ≤ 1
    exact_mod_cast p.in_unit i j
  have caus (i : ℕ) (st : S n) : CausalCompiler.Causal (fun _ => True) (P i st) (ans i st)
      (trialBatches 2 2 4 i) := by
    rw [← length_eq]
    exact OriginalStageProtocol.causal d _ _
  have win (i : ℕ) (st : S n) (A : B n) (ha : ok A) :
      SparseOuter.gives (Aof A) (midpoint st) (tolerance i) (ans i st A) := by
    obtain ⟨p⟩ := ha
    have hε : 0 < tolerance i := div_pos (width_pos i) (by norm_num)
    let a := SparseInput.stage (fun i j => A (i,j)) d (midpoint st) (tolerance i)
    have cert : SparseRun.correct (Aof A) (midpoint st) (tolerance i) a := by
      by_cases fit : 4*d+1 ≤ n
      · obtain ⟨r, _⟩ := p.normalized (by omega) SparseInput.ref
        exact SparseInput.stage_correct _ d r hd _ _ hε
      · simpa only [a, SparseInput.stage, if_neg fit] using
          SparseRun.fullTest_correct (Aof A) (midpoint st) (tolerance i) hε.le
    change SparseOuter.gives _ _ _ a
    cases ha : a with
    | inl x => simpa only [ha, SparseRun.correct, SparseOuter.gives] using cert
    | inr y => simpa only [ha, SparseRun.correct, SparseOuter.gives] using cert
  have cost (i : ℕ) (st : S n) (A : B n) (ha : ok A) :
      (↑(∑ j ∈ range (trialBatches 2 2 4 i), (P i st A j).length) : ℝ)
      ≤ SparseCostScale.costEnvelope n d (tolerance i) := by
    obtain ⟨p⟩ := ha
    rw [← length_eq]
    exact OriginalStageCost.raw_bound A d (midpoint st) (tolerance i) hd
      (div_pos (width_pos i) (by norm_num)) p
  obtain ⟨T, rule, out, hB, hOK⟩ := assemble d hd s hs hs1 ok unit x P ans caus win cost
  refine ⟨T,rule,fun tr => (out tr).row,fun tr => (out tr).col,
    fun tr => midpoint (out tr),hB,?_⟩
  intro A p
  exact hOK (fun ij => A ij.1 ij.2) ⟨p⟩

#print axioms sparse_query_upper
end
end Paper01.Upper.OriginalQueryUpper



